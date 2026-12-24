module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutKept
import Mathlib.Tactic

/-! Both directions of a shortcut chain and the terminal locator link may change during a slab renewal. The independent payload fields never change. -/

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
  {j : Fin 10} {d : Bool} {m : Mem} {r : Row}
open Slab

def stable (j : Fin 10) := j ≠ 2 ∧ j ≠ 7
def payload (j : Fin 10) := j ≠ 1 ∧ stable j

theorem safe_mark (ws : Mark.Writes) : Retiring.Fields h (Mark.applyWrites h ws) i stable := by
  induction ws generalizing h with
  | nil => exact .of_eq rfl
  | cons w ws ih =>
    exact (Fields.protected _ _ _ (by unfold stable;decide : ¬stable 7)).trans (ih (h:=Mark.stamp h w.1 w.2))

theorem safe_clear : Retiring.Fields h (clearRetired h p.old p.vs) i stable := by
  intro r lk
  rw [clearRetired_lookup,lk,Option.map_some]
  exact ⟨_,rfl,fun k n => by simp [apply_ite (fun q : Row => q k),n.2]⟩

theorem safe_hook (e : Hook) (j : Fin 10) (cs : List Cut) (no : e.root ≠ i) :
    Retiring.Fields h (e.result j cs h) i stable := by
  have first : Retiring.Fields h (e.forward j cs h) i stable := by
    rw [Hook.forward]
    cases e.pre
    · exact (Fields.protected _ _ _ (by unfold stable;decide : ¬stable 2)).trans
        (Fields.of_eq (updField_lookup_ne _ _ (mt Option.some.inj no)))
    exact (Fields.protected _ _ _ (by unfold stable;decide : ¬stable 2)).trans
      (Fields.protected _ _ _ (by unfold stable;decide : ¬stable 2))
  exact first.trans ((Fields.protected _ _ _ (by unfold stable;decide : ¬stable 7)).trans
    (Fields.protected _ _ _ (by unfold stable;decide : ¬stable 7)))

theorem payload_read {u : Heap} (out : Slab.Result p j (frame p h b a) u) (lk : h.lookup i = some r)
    (miss : i ∉ b.keys ∪ a.keys) (no : p.hook.root ≠ i) :
    ∃ q, u.lookup i = some q ∧ (∀ j, payload j → q j = r j) ∧
      q 1 = if p.stop = some i then p.after_ else r 1 := by
  have saved : i ∈ (frame p h b a).keys := by
    rw [frame_keys];exact Finset.mem_sdiff.mpr ⟨Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk),miss⟩
  obtain ⟨g,pub,hp⟩ := out.output
  obtain ⟨s,cs,ws,apart,_,_,_,_,rfl⟩ := pub.parts
  have rOff : i ∉ s := fun mem => apart _ mem (Finmap.mem_keys.mp saved)
  have raw : (Shared.rest h b a).lookup i = some r := by
    rw [Shared.rest,Arena.clearedRows_lookup,ite_eq_right (by simpa using miss),lk]
  obtain ⟨q,rd,one⟩ := SpineFront.read_update raw p.stop 1 .nil
  have kept := (safe_clear (p:=p) (h:=frame p h b a) (i:=i)).trans
    ((Fields.of_eq (Finmap.lookup_union_right rOff)).trans ((safe_mark ws).trans (safe_hook p.hook j cs no)))
  obtain ⟨_,mid,same⟩ := kept _ rd
  obtain ⟨_,last,fields⟩ := SpineFront.read_update mid p.stop 1 p.after_
  rw [hp]
  refine ⟨_,last,fun j n => ?_,?_⟩
  · rw [fields,ite_eq_right (fun h => n.1 h.2),same _ n.2,one,
      ite_eq_right (fun h => n.1 h.2)]
  rw [fields,same 1 (by unfold stable;decide),one]
  split_ifs <;> first | rfl | tauto

theorem preserve_payload {u : Heap} (out : Slab.Result p j (frame p h b a) u)
    (miss : i ∉ b.keys ∪ a.keys) (no : p.hook.root ≠ i) :
    Retiring.Fields h u i payload := by
  intro _ rd
  obtain ⟨_,lk,same,_⟩ := payload_read out rd miss no
  exact ⟨_,lk,same⟩

end Replay

end DCH.Unified.Merger.PhysMergerFinal.Finish
