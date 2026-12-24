module

public import DCH.Merger.Machine.RemovalHistory
import Mathlib.Tactic

/-! Every resulting coordinate has its published handle, current caller
base and surviving backlinks before the visibility scan. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.TwoSource
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation SharedHandle.Register
open scoped Classical

variable {d : Bool} {s m u v n : Memory} {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item}
    {pre : List Cell} {old : Cell} {post xs : List Cell} {ids : Cell→ℕ} {pkt : List (Point×ℕ)}
variable (st : Transition d s m u v n I dir l r A B es pre old post xs ids pkt)
include st

theorem Transition.splice_hand {p : Point} (hp : p∈(st.model.A'++st.model.B').map Cell.point) (f : Fin 9) :
    FingerTree.Code.read v.heap (st.model.loc p) f=FingerTree.Code.read u.heap (st.model.loc p) f := by
  have good := (st.hand_safe hp).1
  exact st.splice.field _ _ (.inl good) (.inl (fun h => good (.tail _ (by rw [List.map_append];exact List.mem_append_right _ h))))
    (.inl (fun eq => good (List.mem_cons.mpr (.inl eq))))

theorem Transition.hand_read {p : Point} (hp : p∈(st.model.A'++st.model.B').map Cell.point) {b : ℕ} {o : Owners}
    (fields : Fields u.heap (st.model.loc p) b o) (f : Fin 9)
    (guard_ : st.model.loc p≠locate es old.point ∨ ((Retained.opposite d A B old).isSome ∧ f≠0 ∧ f≠side d)) :
    FingerTree.Code.read n.heap (st.model.loc p) f=FingerTree.Code.read u.heap (st.model.loc p) f := by
  have oldPay := Retained.payload_old st.model.input.ready (Retained.side_in st.was)
  have br := (st.model.run.patch.base ((Retained.extend_patch st.model.input.ext).base oldPay.2))
  rw [st.heap,Retire.read_kept _ _ _ _ _ _ _ (st.hand_safe hp).2 (.inl (Retire.base_away fields br).symm) guard_]
  exact st.splice_hand hp f

theorem Transition.back_read {z : Cell} (hz : z∈st.model.A'++st.model.B') :
    FingerTree.Code.read n.heap z.addr 2=FingerTree.Code.read u.heap z.addr 2 := by
  obtain ⟨sh,hand⟩ := st.cell_away hz
  rw [st.heap,Retire.read_kept _ _ _ _ _ _ _ sh (.inl (base_not_shell (st.original (Retained.side_in st.was)).2 (st.prior hz)).symm) (.inl hand)]
  exact st.splice.field _ _ (.inr (by decide)) (.inr (by decide)) (.inr (by decide))

theorem Transition.owned_source {p : Point} {t : Bool} {z : Cell} (occ : (occurrences st.model.A' st.model.B' p).atSide t=some z) :
    z∈st.model.A'++st.model.B' := by rw [occurrence_side] at occ;exact Retained.side_in (List.mem_of_find?_eq_some occ)

theorem Transition.refs {p : Point} (hp : p∈(st.model.A'++st.model.B').map Cell.point) :
    HistoricalRef n.heap dir I.visible st.model.loc st.model.A' st.model.B' p := by
  by_cases target : p=old.point
  · subst p
    have old_ := List.mem_map_of_mem (f:=Cell.point) (Retained.side_in st.was)
    obtain ⟨z,hz,zp⟩ := List.mem_map.mp hp
    have zz := st.point_old hz zp
    obtain ⟨⟨b,record⟩,back,parent,flag⟩ := st.old_ref old_ st.model.gone
    have loc := st.model.loc_old old_
    have prev := Retained.occurrence_old st.model.input.ready st.was
    have new_ : occurrences st.model.A' st.model.B' old.point=owners (!d) z none := by
      rw [st.model.owner_removed,prev,zz];cases d <;> rfl
    have physical := st.field_old
    obtain ⟨base,vc⟩ := physical
    rw [zz] at vc
    have sames : (occurrences A B old.point).atSide (!d)=some z := by rw [occurrence_side];exact zz
    have oppositeSeparation := st.cell_away hz
    have oldSep : locate es old.point≠old.addr := loc ▸ (st.hand_safe hp).2
    have after : Valid n.heap (locate es old.point) old.point z.base (owners (!d) z none) := by
      rw [st.heap,zz];exact Retire.surviving vc zp (st.prior hz) (st.original (Retained.side_in st.was)) oldSep oppositeSeparation
    have stay (f : Fin 9) (nf : f≠0 ∧ f≠side d) : FingerTree.Code.read n.heap (locate es old.point) f=FingerTree.Code.read u.heap (locate es old.point) f := by
      rw [←loc]
      apply st.hand_read hp (loc.symm ▸ record.toFields) f (.inr ⟨by simp [zz],nf⟩)
    unfold HistoricalRef;rw [loc,new_]
    refine ⟨⟨_,after⟩,?_,(stay 8 (by cases d <;> decide)).trans parent,(stay 2 (by cases d <;> decide)).trans flag⟩
    intro t y oc
    have id : y=z ∧ t=(!d) := by cases t <;> cases d <;> simp_all [owners,Owners.atSide]
    obtain ⟨rfl,rfl⟩ := id
    exact (st.back_read hz).trans (back _ _ sames)
  · obtain ⟨⟨b,prior⟩,back,parent,flag⟩ := st.registered_ref hp target
    have hand (f : Fin 9) := st.hand_read hp prior.toFields f (.inl (st.hand_different hp target))
    refine ⟨⟨b,⟨⟨(hand 0).trans prior.primary,fun t => (hand _).trans (prior.shell t)⟩,prior.owned,
      fun t z occ => ⟨(prior.rows t z occ).1,st.after (st.owned_source occ)⟩⟩⟩,fun t z occ => (st.back_read (st.owned_source occ)).trans (back t z occ),
      (hand 8).trans parent,(hand 2).trans flag⟩

end DCH.Merger.Physical.TwoSource
