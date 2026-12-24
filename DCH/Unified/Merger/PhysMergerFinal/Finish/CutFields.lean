module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutInputs
import Mathlib.Tactic

/-! Each renewal releases its two input buffers. Outside the lane and
cut chain it changes no row. At a locator only marking and the transient
tail link are mutable. -/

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

open Slab

theorem keep_outer {u : Heap} (out : Slab.Result p j (frame p h b a) u) (live : i ∈ h)
    (miss : i ∉ b.keys ∪ a.keys) (off : i ∉ p.writeRows) : u.lookup i = h.lookup i := by
  have saved : i ∈ (frame p h b a).keys := by
    rw [frame_keys];exact Finset.mem_sdiff.mpr ⟨Finmap.mem_keys.mpr live,miss⟩
  have eq := out.agrees (Finset.singleton_subset_iff.mpr saved)
    (Finset.disjoint_singleton_left.mpr off) _ (Finset.mem_singleton_self _)
  exact eq.trans (frame_same miss (fun e => off (by simp [Slab.Plan.writeRows,e])))

abbrev steady (j : Fin 10) := j ≠ 1 ∧ j ≠ 7

theorem steady_update (o : Option ℕ) (w : Word) (j : Fin 10) (at_ : j = 1 ∨ j = 7) :
    Retiring.Fields h (updField h o j w) i steady := by
  intro _ lk
  obtain ⟨_,rd,eq⟩ := SpineFront.read_update lk o j w
  exact ⟨_,rd,fun k n => by rcases at_ with rfl|rfl <;> simp [eq,n.1,n.2]⟩

theorem steady_mark (ws : Mark.Writes) : Retiring.Fields h (Mark.applyWrites h ws) i steady := by
  induction ws generalizing h with
  | nil => exact .of_eq rfl
  | cons w ws ih => exact (steady_update _ _ _ (.inr rfl)).trans (ih (h:=Mark.stamp h w.1 w.2))

theorem steady_clear : Retiring.Fields h (clearRetired h p.old p.vs) i steady := by
  intro r lk
  rw [clearRetired_lookup,lk,Option.map_some]
  exact ⟨_,rfl,fun k n => by simp [apply_ite (fun q : Row => q k),n.2]⟩

theorem keep_locator {u : Heap} (out : Slab.Result p j (frame p h b a) u) (live : i ∈ h)
    (miss : i ∉ b.keys ∪ a.keys) (no : p.hook.root ≠ i) (pre : p.hook.pre ≠ some i) :
    Retiring.Fields h u i steady := by
  have saved : i ∈ (frame p h b a).keys := by
    rw [frame_keys];exact Finset.mem_sdiff.mpr ⟨Finmap.mem_keys.mpr live,miss⟩
  obtain ⟨g,pub,hp⟩ := out.output
  obtain ⟨r,cs,ws,apart,tape,_,_,tr,rfl⟩ := pub.parts
  have rOff : i ∉ r := fun mem => apart _ mem (Finmap.mem_keys.mp saved)
  have last : Slab.tail cs none ≠ some i := by
    intro e
    apply rOff
    rw [←Finmap.mem_keys,tape.keys]
    exact List.mem_toFinset.mpr ((Cut.addr_sub _).subset (List.mem_of_getLast?
      (by simpa [Slab.tail] using e)))
  have first : Retiring.Fields h (frame p h b a) i steady :=
    Fields.trans (.of_eq (by rw [Shared.rest,Arena.clearedRows_lookup,ite_eq_right
      (by simpa using miss)] : (Shared.rest h b a).lookup i = _)) (steady_update _ _ _ (.inl rfl))
  have hook (h : Heap) : (p.hook.forward j cs h).lookup i = h.lookup i := by
    rw [Hook.forward]
    cases eq : p.hook.pre with
    | none => rw [updField_lookup_ne _ _ (by simpa using no),updField_lookup_ne _ _ last]
    | some n =>
      have ne : some n ≠ some i := eq ▸ pre
      rw [updField_lookup_ne _ _ ne,updField_lookup_ne _ _ last]
  rw [hp,Hook.result]
  exact first.trans ((steady_clear (p:=p)).trans ((Fields.of_eq (Finmap.lookup_union_right rOff)).trans
    ((steady_mark ws).trans ((Fields.of_eq (hook _)).trans ((steady_update _ _ _ (.inr rfl)).trans
      ((steady_update _ _ _ (.inr rfl)).trans (steady_update _ _ _ (.inl rfl))))))))

end Replay
end DCH.Unified.Merger.PhysMergerFinal.Finish
