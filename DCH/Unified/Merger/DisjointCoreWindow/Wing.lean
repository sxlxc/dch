module
public import DCH.Unified.Merger.DisjointCoreWindow.GuardCuts
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

def adjacentLoc (x : Data) (east : Bool) (v : Loc) :=
  let vs := x.lane v.side
  let i := vs.idxOf v
  if east then vs[i+1]? else (vs.take i).getLast?

def tip (east : Bool) (c : Cut) := if east then c.left else c.right

def boundaryCut (x : Data) (east : Bool) (v : Loc) :=
  ((adjacentLoc x east v).bind (linkedCut x)).filter fun c => decide ((tip east c).point = v.point)

def wingCut (x : Data) (east : Bool) (v : Loc) :=
  (linkedCut x v).or (boundaryCut x east v)

def cutSlots (q : Option Cut) := (q.map Cut.hitSites).getD noHits

variable {x : Data} {r : ℕ} {h g f k : Heap} {tab : IncidentTable}
  {d east : Bool} {v w : Loc} {c : Cut}

theorem adjacent_at (graph : Graph x r h) (mv : v ∈ x.lane d) {i : ℕ}
    (hi : i < (x.lane d).length) (e : (x.lane d)[i] = v) (east : Bool) :
    adjacentLoc x east v = if east then (x.lane d)[i+1]? else ((x.lane d).take i).getLast? := by
  dsimp only [adjacentLoc]
  rw [lane_side graph mv,← e,(lane_nodup graph d).idxOf_getElem i hi]

theorem adjacent_mem (graph : Graph x r h) (mv : v ∈ x.lane d)
    (m : w ∈ adjacentLoc x east v) : w ∈ x.lane d := by
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp mv
  rw [adjacent_at graph mv hi e] at m
  split at m
  · exact List.mem_of_getElem? m
  exact List.mem_of_mem_take (List.mem_of_getLast? m)

theorem linked_mem (graph : Graph x r h) (mv : v ∈ x.lane d)
    (m : c ∈ linkedCut x v) : c ∈ x.cuts d := by
  rw [← lane_side graph mv]
  exact List.mem_of_find?_eq_some m

theorem linked_addr (graph : Graph x r h) (mv : v ∈ x.all) :
    (linkedCut x v).map Cut.addr = v.shortcut := by
  cases e : linkedCut x v with
  | some c => exact ((linked_iff graph (List.mem_of_find?_eq_some e)).mp e).symm
  | none =>
    cases a : v.shortcut with
    | none => rfl
    | some i =>
      obtain ⟨c,m,rfl⟩ := List.mem_map.mp (graph.shortcut v mv _ a)
      have hit := (linked_iff graph m).mpr a
      rw [e] at hit;contradiction

theorem adjacent_row (live : LiveGraph x r h g tab) (sp : Split k g f)
    (mv : v ∈ x.lane d) (east : Bool) :
    ∃ row, k.lookup v.addr = some row ∧ row 2 = .ptr v.cache ∧
      row 7 = optPtr ((linkedCut x v).map Cut.addr) ∧
      row (if east then 1 else 3) = optPtr ((adjacentLoc x east v).map Loc.addr) := by
  rw [linked_addr live.graph (inAll mv)]
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp mv
  rw [adjacent_at live.graph mv hi e]
  subst v
  obtain ⟨_,_,_,_,_,_,lk⟩ := (live.graph.lanes d).cells i hi
  refine ⟨_,sp.read (live.placed.loc _ (List.mem_toFinset.mpr (inAll mv)) _ lk),rfl,rfl,?_⟩
  cases east
  · change prev _ _ = optPtr (((x.lane d).take i).getLast?.map Loc.addr)
    rw [prev,← List.map_take,List.getLast?_map]
  change next _ _ = optPtr ((x.lane d)[i+1]?.map Loc.addr)
  rw [next,List.getElem?_map]

theorem live_cut_row (live : LiveGraph x r h g tab) (sp : Split k g f) (mc : c ∈ x.cuts d) :
    ∃ before tail, k.lookup c.addr = some (cutRow c before tail) := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mc
  have lk := ((live.graph.lanes d).cut i hi).2.2
  exact ⟨_,_,sp.read (live.cut_keep
    (List.mem_flatMap.mpr ⟨_,Cut.both mc,List.mem_cons_self⟩) lk)⟩

theorem cut_ends (graph : Graph x r h) (mc : c ∈ x.cuts d) :
    h.lookup c.left.cache = some (cutPointRow c.left.point) ∧
    h.lookup c.right.cache = some (cutPointRow c.right.point) := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mc
  exact ⟨((graph.lanes d).cut i hi).1,((graph.lanes d).cut i hi).2.1⟩

theorem live_ends (live : LiveGraph x r h g tab) (sp : Split k g f) (mc : c ∈ x.cuts d) :
    k.lookup c.left.cache = some (cutPointRow c.left.point) ∧
    k.lookup c.right.cache = some (cutPointRow c.right.point) := by
  obtain ⟨l,r⟩ := cut_ends live.graph mc
  exact ⟨sp.read (live.cut_keep (List.mem_flatMap.mpr ⟨_,Cut.both mc,by simp [Cut.ids]⟩) l),
    sp.read (live.cut_keep (List.mem_flatMap.mpr ⟨_,Cut.both mc,by simp [Cut.ids]⟩) r)⟩

end DCH.Unified.Merger.DisjointCoreWindow
