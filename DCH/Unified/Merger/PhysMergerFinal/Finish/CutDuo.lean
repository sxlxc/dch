module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutUnique
import Mathlib.Tactic

/-! A pair of live renewal footprints suffices for the sequential
machine. The same partitions describe every possible execution. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate MergerBands SymbolicCreate
open TieBookWrapper (Heap Row Split Mem)
open BackChain Retiring RenewPrep
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Replay
variable {h g f a b : Heap} {i : ℕ} {vs : List Loc} {p : Slab.Plan}
  {j : Fin 10} {d : Bool} {m : Mem}


open Shared
variable {q : Slab.Plan} {u v l r c e x y : Heap}

def frame (p : Slab.Plan) (h b a : Heap) := p.slice (rest h b a)

theorem frame_keys : (frame p h b a).keys = h.keys \ (b.keys ∪ a.keys) := by
  rw [frame,Slab.Plan.slice,updField_keys,rest,Arena.clearedRows_keys,Finset.toList_toFinset]

theorem frame_same (outside : i ∉ b.keys ∪ a.keys) (stop : p.stop ≠ some i) :
    (frame p h b a).lookup i = h.lookup i := by
  rw [frame,Slab.Plan.slice,updField_lookup_ne _ _ stop,rest,Arena.clearedRows_lookup,
    ite_eq_right (by simpa using outside)]

structure Duo (p q : Slab.Plan) (h l r b a c e x y : Heap) : Prop where
  west : Slab.Footprint p l b a x
  east : Slab.Footprint q r c e y
  left : Agrees l h (b.keys ∪ a.keys ∪ x.keys)
  right : Agrees r h (c.keys ∪ e.keys ∪ y.keys)
  away : Disjoint (c.keys ∪ e.keys ∪ y.keys) (b.keys ∪ a.keys ∪ changed p)
  root : p.hook.root ∉ c.keys ∪ e.keys

theorem Duo.first (a₀ : Duo p q h l r b a c e x y) :
    Slab.Ready p h (frame p h b a) :=
  preserve a₀.west (a₀.left.mono Finset.subset_union_left)
    (fun i m => .of_eq (a₀.left i (Finset.mem_union_right _ m)))

theorem Duo.second (a₀ : Duo p q h l r b a c e x y)
    (out : Slab.Result p 6 (frame p h b a) u) :
    Slab.Ready q u (frame q u c e) := by
  let ids := c.keys ∪ e.keys ∪ y.keys
  have miss (i) (m : i ∈ ids) : i ∉ b.keys ∪ a.keys ∧ i ∉ changed p :=
    not_or.mp (by simpa only [Finset.mem_union] using
      (Finset.disjoint_left.mp a₀.away m))
  have inR : ids ⊆ r.keys := Finset.Subset.trans Finset.subset_union_left a₀.east.live
  have live : ids ⊆ (frame p h b a).keys := by
    rw [frame_keys]
    intro i m
    exact Finset.mem_sdiff.mpr ⟨Finmap.mem_keys.mpr
      (a₀.right.mem m (Finmap.mem_keys.mp (inR m))),(miss i m).1⟩
  have keep : Agrees r (frame p h b a) ids := by
    intro i m
    exact (frame_same (miss i m).1 (fun e => (miss i m).2 (by simp [changed,e]))).trans (a₀.right i m)
  apply preserve a₀.east
  · have dis : Disjoint (c.keys ∪ e.keys) p.writeRows := by
      apply Finset.disjoint_left.mpr
      intro i m n
      rcases List.mem_cons.mp (List.mem_toFinset.mp n) with rfl | n
      · exact a₀.root m
      exact (miss _ (Finset.mem_union_left _ m)).2 (List.mem_toFinset.mpr n)
    have same := out.agrees (Finset.subset_union_left.trans live) dis
    exact fun i m => (same i m).trans (keep i (Finset.mem_union_left _ m))
  intro i m
  have mem : i ∈ ids := Finset.mem_union_right _ m
  exact Fields.trans (.of_eq (keep _ mem)) (result_read out (live mem) (miss _ mem).2)

theorem Duo.cut (a₀ : Duo p q h l r b a c e x y) :
    CutInput p q h (frame p h b a) :=
  ⟨a₀.first,fun _ out => ⟨_,a₀.second out⟩⟩

theorem Duo.results (a₀ : Duo p q h l r b a c e x y)
    (cut : CutInput p q h f) (done : Renewed p q f v) :
    ∃ u, Slab.Result p 6 (frame p h b a) u ∧ Slab.Result q 7 (frame q u c e) v := by
  obtain ⟨u,g,first,right,last⟩ := done.parts
  rw [unique cut.left a₀.first] at first
  rw [unique right (a₀.second first)] at last
  exact ⟨u,first,last⟩

end Replay
end DCH.Unified.Merger.PhysMergerFinal.Finish
