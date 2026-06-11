// cargo-packer — помощник логиста для укладки сборных грузов в фуру.
//
// Алгоритм: эвристика "крайних точек" (extreme points) с жёсткими проверками:
//   - коробка не выходит за габариты кузова и не пересекается с другими;
//   - коробка выше пола должна опираться минимум на 80% площади основания;
//   - нагрузка сверху на каждую коробку не превышает её допустимую (maxLoad),
//     вес распространяется вниз по цепочке опор пропорционально площади контакта;
//   - на хрупкие коробки ничего не ставится (maxLoad = 0);
//   - грузы с флагом "только на пол" размещаются только на полу;
//   - суммарный вес не превышает грузоподъёмность фуры.
//
// Все перечисленные ограничения соблюдаются гарантированно. Сама раскладка —
// эвристика (задача 3D bin packing NP-полна), поэтому она "очень хорошая",
// но не доказуемо оптимальная по объёму.
package main

import (
	"embed"
	"encoding/json"
	"io/fs"
	"log"
	"math"
	"net/http"
	"sort"
)

//go:embed static
var staticFS embed.FS

const eps = 0.5 // допуск в сантиметрах
const minSupport = 0.80

// ---------- Модель данных ----------

type Truck struct {
	L          float64 `json:"l"` // длина, см (ось X, от кабины к задним дверям)
	W          float64 `json:"w"` // ширина, см (ось Y)
	H          float64 `json:"h"` // высота, см (ось Z)
	MaxPayload float64 `json:"maxPayload"`
}

type ItemType struct {
	Name      string  `json:"name"`
	L         float64 `json:"l"`
	W         float64 `json:"w"`
	H         float64 `json:"h"`
	Weight    float64 `json:"weight"`
	Qty       int     `json:"qty"`
	Fragility string  `json:"fragility"` // sturdy | normal | fragile
	MaxLoad   float64 `json:"maxLoad"`   // допустимая нагрузка сверху, кг
	FloorOnly bool    `json:"floorOnly"`
}

type PackRequest struct {
	Truck Truck      `json:"truck"`
	Items []ItemType `json:"items"`
}

type support struct {
	idx   int     // индекс опорной коробки в placed
	share float64 // доля веса, передаваемая этой опоре
}

type placed struct {
	typeIdx    int
	name       string
	x, y, z    float64
	l, w, h    float64
	weight     float64
	maxLoad    float64
	fragility  string
	supporters []support
	loadOnTop  float64
}

type PlacedOut struct {
	Name      string  `json:"name"`
	TypeIdx   int     `json:"typeIdx"`
	X         float64 `json:"x"`
	Y         float64 `json:"y"`
	Z         float64 `json:"z"`
	L         float64 `json:"l"`
	W         float64 `json:"w"`
	H         float64 `json:"h"`
	Weight    float64 `json:"weight"`
	Fragility string  `json:"fragility"`
	LoadOnTop float64 `json:"loadOnTop"`
	Order     int     `json:"order"`
}

type UnplacedOut struct {
	Name   string `json:"name"`
	Qty    int    `json:"qty"`
	Reason string `json:"reason"`
}

type Stats struct {
	PlacedCount    int     `json:"placedCount"`
	TotalCount     int     `json:"totalCount"`
	TotalWeight    float64 `json:"totalWeight"`
	MaxPayload     float64 `json:"maxPayload"`
	VolumeUsed     float64 `json:"volumeUsed"`  // м³
	VolumeTruck    float64 `json:"volumeTruck"` // м³
	VolumePercent  float64 `json:"volumePercent"`
	UsedLength     float64 `json:"usedLength"` // занятая длина кузова, см
	WeightPercent  float64 `json:"weightPercent"`
}

type PackResponse struct {
	Placements []PlacedOut   `json:"placements"`
	Unplaced   []UnplacedOut `json:"unplaced"`
	Stats      Stats         `json:"stats"`
}

// ---------- Геометрия ----------

type point struct{ x, y, z float64 }

func overlap1D(a1, a2, b1, b2 float64) float64 {
	lo := math.Max(a1, b1)
	hi := math.Min(a2, b2)
	if hi-lo <= 0 {
		return 0
	}
	return hi - lo
}

func intersects(p placed, x, y, z, l, w, h float64) bool {
	return overlap1D(p.x, p.x+p.l, x, x+l) > eps &&
		overlap1D(p.y, p.y+p.w, y, y+w) > eps &&
		overlap1D(p.z, p.z+p.h, z, z+h) > eps
}

// ---------- Упаковщик ----------

type packer struct {
	truck       Truck
	placed      []placed
	candidates  []point
	totalWeight float64
}

func newPacker(t Truck) *packer {
	return &packer{truck: t, candidates: []point{{0, 0, 0}}}
}

// findSupporters возвращает опоры под основанием (x..x+l, y..y+w) на высоте z
// и суммарную площадь контакта.
func (pk *packer) findSupporters(x, y, z, l, w float64) ([]support, float64) {
	var sups []support
	var area float64
	for i, p := range pk.placed {
		if math.Abs(p.z+p.h-z) > eps {
			continue
		}
		a := overlap1D(p.x, p.x+p.l, x, x+l) * overlap1D(p.y, p.y+p.w, y, y+w)
		if a > eps {
			sups = append(sups, support{idx: i, share: a})
			area += a
		}
	}
	for i := range sups {
		sups[i].share /= area // нормируем в доли
	}
	return sups, area
}

// propagate собирает добавочную нагрузку на все коробки в цепочке опор.
func (pk *packer) propagate(adds map[int]float64, sups []support, weight float64) {
	for _, s := range sups {
		wPart := weight * s.share
		adds[s.idx] += wPart
		pk.propagate(adds, pk.placed[s.idx].supporters, wPart)
	}
}

// tryPlace проверяет позицию и при успехе фиксирует размещение.
func (pk *packer) tryPlace(it ItemType, ti int, x, y, z, l, w float64) bool {
	h := it.H
	// габариты кузова
	if x+l > pk.truck.L+eps || y+w > pk.truck.W+eps || z+h > pk.truck.H+eps {
		return false
	}
	// пересечения
	for _, p := range pk.placed {
		if intersects(p, x, y, z, l, w, h) {
			return false
		}
	}
	var sups []support
	if z > eps {
		if it.FloorOnly {
			return false
		}
		var area float64
		sups, area = pk.findSupporters(x, y, z, l, w)
		if area < minSupport*l*w {
			return false // опора меньше 80% основания
		}
		// проверка допустимой нагрузки по всей цепочке опор
		adds := map[int]float64{}
		pk.propagate(adds, sups, it.Weight)
		for idx, add := range adds {
			if pk.placed[idx].loadOnTop+add > pk.placed[idx].maxLoad+eps {
				return false
			}
		}
		for idx, add := range adds {
			pk.placed[idx].loadOnTop += add
		}
	}
	maxLoad := it.MaxLoad
	if it.Fragility == "fragile" {
		maxLoad = 0
	}
	pk.placed = append(pk.placed, placed{
		typeIdx: ti, name: it.Name,
		x: x, y: y, z: z, l: l, w: w, h: h,
		weight: it.Weight, maxLoad: maxLoad, fragility: it.Fragility,
		supporters: sups,
	})
	pk.totalWeight += it.Weight
	// новые точки-кандидаты
	pk.candidates = append(pk.candidates,
		point{x + l, y, z}, point{x, y + w, z}, point{x, y, z + h})
	return true
}

// placeOne пытается разместить одну коробку типа it (с поворотом по вертикальной оси).
func (pk *packer) placeOne(it ItemType, ti int) bool {
	if pk.totalWeight+it.Weight > pk.truck.MaxPayload+eps {
		return false
	}
	cands := make([]point, len(pk.candidates))
	copy(cands, pk.candidates)
	// сначала ниже, затем ближе к кабине, затем к борту
	sort.Slice(cands, func(i, j int) bool {
		if math.Abs(cands[i].z-cands[j].z) > eps {
			return cands[i].z < cands[j].z
		}
		if math.Abs(cands[i].x-cands[j].x) > eps {
			return cands[i].x < cands[j].x
		}
		return cands[i].y < cands[j].y
	})
	rotations := [][2]float64{{it.L, it.W}}
	if math.Abs(it.L-it.W) > eps {
		rotations = append(rotations, [2]float64{it.W, it.L})
	}
	for _, c := range cands {
		for _, r := range rotations {
			if pk.tryPlace(it, ti, c.x, c.y, c.z, r[0], r[1]) {
				return true
			}
		}
	}
	return false
}

func fragRank(f string) int {
	switch f {
	case "sturdy":
		return 0
	case "fragile":
		return 2
	default:
		return 1
	}
}

func pack(req PackRequest) PackResponse {
	pk := newPacker(req.Truck)

	type unit struct {
		it ItemType
		ti int
	}
	var units []unit
	total := 0
	for ti, it := range req.Items {
		if it.Qty <= 0 {
			it.Qty = 1
		}
		if it.Fragility == "fragile" {
			it.MaxLoad = 0
		}
		for k := 0; k < it.Qty; k++ {
			units = append(units, unit{it, ti})
			total++
		}
	}
	// порядок размещения: только-на-пол → прочные → обычные → хрупкие;
	// внутри группы — тяжёлые и крупные первыми
	sort.SliceStable(units, func(i, j int) bool {
		a, b := units[i].it, units[j].it
		if a.FloorOnly != b.FloorOnly {
			return a.FloorOnly
		}
		if fragRank(a.Fragility) != fragRank(b.Fragility) {
			return fragRank(a.Fragility) < fragRank(b.Fragility)
		}
		if a.Weight != b.Weight {
			return a.Weight > b.Weight
		}
		if a.L*a.W != b.L*b.W {
			return a.L*a.W > b.L*b.W
		}
		return a.H > b.H
	})

	unplacedCount := map[int]int{}
	unplacedReason := map[int]string{}
	for _, u := range units {
		if pk.totalWeight+u.it.Weight > pk.truck.MaxPayload+eps {
			unplacedCount[u.ti]++
			unplacedReason[u.ti] = "превышена грузоподъёмность фуры"
			continue
		}
		if !pk.placeOne(u.it, u.ti) {
			unplacedCount[u.ti]++
			unplacedReason[u.ti] = "не нашлось места с соблюдением правил (опора, нагрузка, габариты)"
		}
	}

	// порядок погрузки: от кабины к дверям, снизу вверх
	idxs := make([]int, len(pk.placed))
	for i := range idxs {
		idxs[i] = i
	}
	sort.Slice(idxs, func(i, j int) bool {
		a, b := pk.placed[idxs[i]], pk.placed[idxs[j]]
		if math.Abs(a.x-b.x) > eps {
			return a.x < b.x
		}
		if math.Abs(a.z-b.z) > eps {
			return a.z < b.z
		}
		return a.y < b.y
	})

	resp := PackResponse{Placements: []PlacedOut{}, Unplaced: []UnplacedOut{}}
	var volUsed, usedLen float64
	for ord, i := range idxs {
		p := pk.placed[i]
		volUsed += p.l * p.w * p.h
		if p.x+p.l > usedLen {
			usedLen = p.x + p.l
		}
		resp.Placements = append(resp.Placements, PlacedOut{
			Name: p.name, TypeIdx: p.typeIdx,
			X: p.x, Y: p.y, Z: p.z, L: p.l, W: p.w, H: p.h,
			Weight: p.weight, Fragility: p.fragility,
			LoadOnTop: math.Round(p.loadOnTop*10) / 10,
			Order:     ord + 1,
		})
	}
	for ti, cnt := range unplacedCount {
		resp.Unplaced = append(resp.Unplaced, UnplacedOut{
			Name: req.Items[ti].Name, Qty: cnt, Reason: unplacedReason[ti],
		})
	}
	sort.Slice(resp.Unplaced, func(i, j int) bool { return resp.Unplaced[i].Name < resp.Unplaced[j].Name })

	volTruck := req.Truck.L * req.Truck.W * req.Truck.H
	resp.Stats = Stats{
		PlacedCount: len(pk.placed),
		TotalCount:  total,
		TotalWeight: math.Round(pk.totalWeight*10) / 10,
		MaxPayload:  req.Truck.MaxPayload,
		VolumeUsed:  math.Round(volUsed/1e6*100) / 100,
		VolumeTruck: math.Round(volTruck/1e6*100) / 100,
		VolumePercent: math.Round(volUsed/volTruck*1000) / 10,
		UsedLength:    math.Round(usedLen),
		WeightPercent: math.Round(pk.totalWeight/req.Truck.MaxPayload*1000) / 10,
	}
	return resp
}

// ---------- HTTP ----------

func handlePack(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodPost {
		http.Error(w, "POST only", http.StatusMethodNotAllowed)
		return
	}
	var req PackRequest
	if err := json.NewDecoder(r.Body).Decode(&req); err != nil {
		http.Error(w, "некорректный JSON: "+err.Error(), http.StatusBadRequest)
		return
	}
	if req.Truck.L <= 0 || req.Truck.W <= 0 || req.Truck.H <= 0 || req.Truck.MaxPayload <= 0 {
		http.Error(w, "укажите габариты и грузоподъёмность фуры", http.StatusBadRequest)
		return
	}
	for _, it := range req.Items {
		if it.L <= 0 || it.W <= 0 || it.H <= 0 || it.Weight <= 0 {
			http.Error(w, "у груза \""+it.Name+"\" должны быть положительные размеры и вес", http.StatusBadRequest)
			return
		}
	}
	w.Header().Set("Content-Type", "application/json; charset=utf-8")
	json.NewEncoder(w).Encode(pack(req))
}

func main() {
	sub, _ := fs.Sub(staticFS, "static")
	http.Handle("/", http.FileServer(http.FS(sub)))
	http.HandleFunc("/api/pack", handlePack)
	addr := ":8080"
	log.Println("Помощник логиста запущен: http://localhost" + addr)
	log.Fatal(http.ListenAndServe(addr, nil))
}
