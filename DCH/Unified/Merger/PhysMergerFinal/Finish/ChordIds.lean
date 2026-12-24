module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ChordResident
import Mathlib.Tactic

/-! A cut insertion adds exactly its three addresses to the record set. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Chord
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {x : Data} {b : Bool} {u : Cut} {z : SiteData} {pre tail : List Loc}

def pool (x : Data) := x.cuts false ++ x.cuts true
def first (x : Data) (d : Bool) := ((x.cuts d).map Cut.addr).head?

theorem mem_pool (m : u ∈ x.cuts b) : u ∈ pool x := by
  cases b
  · exact List.mem_append_left _ m
  exact List.mem_append_right _ m

theorem mem_all (m : v ∈ x.lane b) : v ∈ x.all := by
  cases b
  · exact List.mem_append_left _ m
  exact List.mem_append_right _ m

theorem mem_both (m : z ∈ x.archive b) : z ∈ x.both := by
  cases b
  · exact List.mem_append_left _ m
  exact List.mem_append_right _ m

theorem first_mem (e : first x d = some i) : i ∈ (pool x).map Cut.addr := by
  obtain ⟨_,m,rfl⟩ := List.mem_map.mp (List.mem_of_head? e)
  exact List.mem_map_of_mem (mem_pool m)

theorem ids_eq (x : Data) (c : Cut) (vs : List Loc) (d : Bool) (root : ℕ) :
    ((augment d c vs x).ids root).toFinset = (x.ids root).toFinset ∪ c.ids.toFinset ∧
      ((augment d c vs x).ids root).length = (x.ids root).length + c.ids.length := by
  have sites : (augment d c vs x).both.flatMap SiteData.ids = x.both.flatMap SiteData.ids := by
    rw [both,List.flatMap_map]
    exact List.flatMap_congr fun _ _ => ids
  have eq (b) : ((x.cuts b).map (paintCut c.addr vs)).flatMap Cut.ids =
      (x.cuts b).flatMap Cut.ids := by rw [List.flatMap_map];rfl
  have maps (f : Loc → ℕ) (same : ∀ v, f (paint c.addr vs v) = f v) :
      (augment d c vs x).all.map f = x.all.map f := by
    rw [all_,List.map_map]
    exact List.map_congr_left fun _ _ => same _
  simp only [Data.ids,sites,maps Loc.addr (fun _ => rfl),maps Loc.cache (fun _ => rfl),
    maps Loc.node (fun _ => rfl),List.flatMap_append]
  cases d <;>
    simp only [augment,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,
      List.nil_append,List.cons_append,List.flatMap_cons,eq] <;>
    constructor
  all_goals first | (simp only [List.length_cons,List.length_append];omega) |
    (ext; simp only [List.toFinset_append,List.toFinset_cons,Finset.mem_insert,Finset.mem_union];tauto)

theorem Output.ids (o : Output h g root d l r vs top c)
    (nd : (x.ids root).Nodup) (live : ∀ i ∈ x.ids root, i ∈ h) :
    ((augment d c vs x).ids root).Nodup ∧ ∀ i ∈ (augment d c vs x).ids root, i ∈ g := by
  obtain ⟨a,sp,blk⟩ := o.split
  have eq : (x.ids root).toFinset ⊆ (placed h root d vs top c.addr).keys := by
    rw [placed_keys]
    exact fun i m => Finmap.mem_keys.mpr (live i (List.mem_toFinset.mp m))
  obtain ⟨keys,len⟩ := ids_eq x c vs d root
  constructor
  · apply (Multiset.toFinset_card_eq_card_iff_nodup
        (m:=((augment d c vs x).ids root : Multiset ℕ))).mp
    change ((augment d c vs x).ids root).toFinset.card = ((augment d c vs x).ids root).length
    rw [keys,len,Finset.card_union_of_disjoint,List.toFinset_card_of_nodup nd,
      List.toFinset_card_of_nodup blk.inv.simple]
    rw [←blk.inv.keys]
    exact Finset.disjoint_left.mpr fun i m n => sp.sep i (Finmap.mem_keys.mp (eq m))
      (Finmap.mem_keys.mp n)
  intro i mi
  have n := List.mem_toFinset.mpr mi
  rw [keys,←blk.inv.keys] at n
  rw [←Finmap.mem_keys,sp.eq,Finmap.keys_union]
  exact Finset.mem_union.mpr ((Finset.mem_union.mp n).imp (fun m => eq m) id)

end DCH.Unified.Merger.PhysMergerFinal.Finish.Chord
