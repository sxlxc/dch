module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutFields
import Mathlib.Tactic

/-! Exact locator and shortcut updates for an empty replacement deck. -/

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


theorem blank_read {u : Heap} (out : Slab.Result p j (frame p h b a) u)
    (blank : p.w.result.2 = []) (miss : i ∉ b.keys ∪ a.keys) (no : p.hook.root ≠ i)
    {r : Row} (rd : h.lookup i = some r) :
    ∃ s, u.lookup i = some s ∧ ∀ k, k ≠ 1 →
      s k = if p.hook.post = some i ∧ k = 7 then optPtr p.hook.pre else
        if p.hook.pre = some i ∧ k = 2 then optPtr p.hook.post else
          if i ∈ p.vs.map Loc.addr ∧ k = 7 then clearWord p.old (r 7) else r k := by
  have live := Finmap.mem_iff.mpr (show ∃ _, h.lookup i = some _ from ⟨r,rd⟩)
  have saved : i ∈ (frame p h b a).keys := by
    rw [frame_keys];exact Finset.mem_sdiff.mpr ⟨Finmap.mem_keys.mpr live,miss⟩
  obtain ⟨g,pub,hp⟩ := out.output
  obtain ⟨x,cs,ws,apart,tape,eq,_,tr,rfl⟩ := pub.parts
  have rOff : i ∉ x := fun mem => apart _ mem (Finmap.mem_keys.mp saved)
  rw [blank,List.map_eq_nil_iff] at eq
  subst cs
  have eqws : ws = [] := by generalize p.vs = vs at tr;cases tr;rfl
  subst ws
  have first : (Shared.rest h b a).lookup i = some r := by
    rw [Shared.rest,Arena.clearedRows_lookup,ite_eq_right (by simpa using miss),rd]
  obtain ⟨m,lm,em⟩ := SpineFront.read_update first p.stop 1 .nil
  let n := if i ∈ p.vs.map Loc.addr then Function.update m 7 (clearWord p.old (m 7)) else m
  have ln : (x ∪ clearRetired (frame p h b a) p.old p.vs).lookup i = some n := by
    rw [Finmap.lookup_union_right rOff,clearRetired_lookup]
    change Option.map _ ((updField _ _ _ _).lookup _) = _
    rw [lm];rfl
  have forward : ∃ y, (p.hook.forward j [] (x ∪ clearRetired (frame p h b a) p.old p.vs)).lookup i =
      some y ∧ ∀ k, y k = if p.hook.pre = some i ∧ k = 2 then optPtr p.hook.post else n k := by
    rw [Hook.forward]
    cases eq : p.hook.pre with
    | none =>
      rw [updField_lookup_ne _ _ (by simpa using no)]
      exact ⟨_,ln,fun _ => rfl⟩
    | some a => exact SpineFront.read_update ln _ _ _
  obtain ⟨y,ly,ey⟩ := forward
  obtain ⟨z,lz,ez⟩ := SpineFront.read_update ly p.hook.post 7 (optPtr p.hook.pre)
  obtain ⟨o,lo,eo⟩ := SpineFront.read_update lz p.stop 1 p.after_
  rw [hp]
  refine ⟨_,lo,?_⟩
  intro k ne
  simp only [eo,ne,and_false,ite_false,ez,ey]
  have e : n k = if i ∈ p.vs.map Loc.addr ∧ k = 7 then clearWord p.old (r 7) else r k := by
    by_cases mem : i ∈ p.vs.map Loc.addr <;> simp [n,mem,Function.update_apply,em,ne]
  rw [e]

end Replay
end DCH.Unified.Merger.PhysMergerFinal.Finish
