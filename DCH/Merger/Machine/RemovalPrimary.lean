module

public import DCH.Merger.Machine.RemovalRefs
public import DCH.Merger.Machine.RemovalKeys
import Mathlib.Tactic

/-! A public handle keeps its former preferred base whenever some
occurrence at its coordinate still owns that base after replacement. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.TwoSource
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation SharedHandle.Register
open scoped Classical

variable {d : Bool} {s m u v n : Memory} {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item}
    {pre : List Cell} {old : Cell} {post xs : List Cell} {ids : Cell→ℕ} {pkt : List (Point×ℕ)}
variable (st : Transition d s m u v n I dir l r A B es pre old post xs ids pkt)
include st

theorem Transition.staged (privacy : ∀ z∈xs,z.base∉[dir,l,r]) :
    Staged n st.model.next dir l r st.model.A' st.model.B' st.model.loc I.visible :=
  ⟨st.model.legal.result,⟨st.root,st.directory.header false,st.directory.header true,st.thread false,st.thread true⟩,
    st.directory,st.model.nextSide false,st.model.nextSide true,st.model.shells,st.model.reserved privacy,
    fun _ hp _ hq => st.model.uniqueHandle hp hq,fun _ => st.model.separate,fun _ => st.model.privateHeaders,
    fun _ => st.refs,fun _ => st.model.survivors⟩

theorem Transition.preserve {p : Point} {a : ℕ} (hp : p∈I.visible)
    (stored : FingerTree.Code.read s.heap (locate es p) 0=some (.ptr a))
    (owned : (basesOf st.model.A' st.model.B').owns st.model.next p a) :
    FingerTree.Code.read n.heap (st.model.loc p) 0=some (.ptr a) := by
  obtain ⟨t,mem,id⟩ := owned
  rw [←st.model.nextSide] at mem
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
  have zbase : z.base=a := (st.model.base_id hz).symm.trans id
  have inNew := Retained.side_in (st.model.cellSide t ▸ hz)
  have point := List.mem_map_of_mem (f:=Cell.point) inNew
  by_cases target : z.point=old.point
  · have at_ := st.point_old inNew target
    have down : occurrences st.model.A' st.model.B' z.point=owners (!d) z none := by
      rw [target,st.model.owner_removed,Retained.occurrence_old st.model.input.ready st.was,at_]; cases d <;> rfl
    obtain ⟨⟨b,va⟩,_⟩ := st.refs point
    obtain ⟨tt,zz,oc,was⟩ := va.owned
    rw [down] at oc
    have eq : zz=z := by cases d <;> cases tt <;> simp_all [owners,Owners.atSide]
    exact ((eq ▸ was).symm.trans zbase) ▸ va.primary
  · obtain ⟨⟨_,oldRef⟩,_⟩ := st.registered_ref point target
    have after := st.hand_read point oldRef.toFields 0 (.inl (st.hand_different point target))
    have prev := st.model.run.patch.payload _ 0 _ (.inl rfl) (Extends.read st.model.input.ext stored)
    exact after.trans (st.model.stable hp ▸ prev)

end DCH.Merger.Physical.TwoSource
