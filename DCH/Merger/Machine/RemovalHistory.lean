module

public import DCH.Merger.Machine.RemovalMemory
import Mathlib.Tactic

/-! Identify the exact historical flag, ownership pair, and backlinks
of all handles after registration. A shared old handle retains its old
flag and representative even if its other source has a new caller base. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.TwoSource
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation SharedHandle.Register
open scoped Classical

def OwnedRef (h : Storage) (dir a : ℕ) (p : Point) (o : Owners) (flag : Word) :=
  (∃ b, Valid h a p b o) ∧ Backlinks h a o ∧ FingerTree.Code.read h a 8=some (.ptr dir) ∧ FingerTree.Code.read h a 2=some flag

variable {d : Bool} {s m u v n : Memory} {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item}
    {pre : List Cell} {old : Cell} {post xs : List Cell} {ids : Cell→ℕ} {pkt : List (Point×ℕ)}
variable (st : Transition d s m u v n I dir l r A B es pre old post xs ids pkt)
include st

theorem Transition.old_ref {p : Point} (hp : p∈(A++B).map Cell.point) (skip : p∉xs.map Cell.point) :
    OwnedRef u.heap dir (locate es p) p (occurrences A B p) (if p∈I.visible then .ptr (locate es p) else .nil) := by
  obtain ⟨_,back,par,flag⟩ := st.model.input.ready.indexed.refs p hp
  have live := Retained.read_live par
  have no := outside_packet (data:=st.model.input) live
  have off := untouched_handle (data:=st.model.input) live (fun q hq z val eq => by
    obtain ⟨mem,pt,id,_⟩ := oldAt_some val
    have hv := List.mem_map_of_mem (f:=Cell.point) (Retained.side_in mem)
    rw [pt] at hv
    exact skip ((st.model.input.ready.indexed.uniqueHandle _ hp _ hv (eq.trans id)) ▸ List.mem_map_of_mem (f:=Cell.point) hq))
  have safe : locate es p≠dir := (st.model.input.ready.indexed.privateHeaders _ hp).2.2
  refine ⟨st.reg.previous hp skip,?_,st.model.run.fields _ _ _ no off (.inl safe) (Extends.read st.model.input.ext par),
    st.model.run.fields _ _ _ no off (.inl safe) (Extends.read st.model.input.ext flag)⟩
  intro t z occ
  rw [occurrence_side] at occ
  have mem := Retained.side_in (List.mem_of_find?_eq_some occ)
  have alive := Retained.read_live (Retained.payload_old st.model.input.ready mem).1
  apply st.model.run.fields _ _ _ (outside_packet (data:=st.model.input) alive) (untouched_handle (data:=st.model.input) alive ?_) (.inr (by decide))
  · apply Extends.read st.model.input.ext;exact back t z ((occurrence_side A B p t) ▸ occ)
  · intro q _ other found eq
    obtain ⟨_,e,he,id,_⟩ := st.model.input.ready.opposite_location found
    exact st.model.input.ready.separate (List.mem_map_of_mem (f:=Item.addr) he) ((eq.trans id.symm) ▸ List.mem_map_of_mem (f:=Cell.addr) mem)

theorem Transition.registered_ref {p : Point} (hp : p∈(st.model.A'++st.model.B').map Cell.point) (diff : p≠old.point) :
    OwnedRef u.heap dir (st.model.loc p) p (occurrences st.model.A' st.model.B' p)
      (if p∈I.visible then .ptr (st.model.loc p) else .nil) := by
  by_cases fresh : p∈xs.map Cell.point
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp fresh
    rw [st.model.owner_fresh hz,st.model.loc_new hz]
    have row := st.model.run.rows z hz
    refine ⟨⟨_,row.valid⟩,row.back,row.parent,?_⟩
    have flag : mark (st.model.src z)=(if z.point∈I.visible then Word.ptr (ids z) else .nil) := by
      cases eq : st.model.src z with
      | none =>
        have unseen : z.point∉I.visible := by
          intro seen
          obtain ⟨y,mem,pt⟩ := st.model.old_position (st.model.oldVisible seen) fresh
          have hit : Partners.partner z.point (cells (!d) A B)=some y := pt ▸ partner_eq (st.model.input.ready.order _) mem
          simp [RemovalModel.Context.src,oldAt,hit] at eq
        simp [mark,unseen]
      | some o =>
        obtain ⟨_,_,id,flag⟩ := oldAt_some eq
        rw [st.model.run.shared _ hz _ eq];simp [mark,flag,markWord,id]
    exact flag ▸ row.marked
  · have prev : p∈(A++B).map Cell.point := by
      by_contra fail
      obtain ⟨z,hz,pt⟩ := st.model.insert_origin hp fail
      exact fresh (pt ▸ List.mem_map_of_mem (f:=Cell.point) hz)
    rw [st.model.owner_same diff fresh,st.model.loc_old prev]
    exact st.old_ref prev fresh

theorem Transition.hand_safe {p : Point} (hp : p∈(st.model.A'++st.model.B').map Cell.point) :
    st.model.loc p∉localAddrs (headers l r d) pre post xs ∧ st.model.loc p≠old.addr := by
  have kept {z : Cell} (h : z∈pre++post++xs) : z∈st.model.A'++st.model.B' := by
    apply Retained.side_in (d:=d)
    rw [st.model.cellSide,st.model.changed]
    simp only [List.mem_append] at h ⊢;tauto
  constructor
  · intro hit
    rcases List.mem_cons.mp hit with same|cell
    · have sep := st.model.privateHeaders hp
      cases d <;> first | exact sep.1 same | exact sep.2.1 same
    · obtain ⟨z,hz,id⟩ := List.mem_map.mp cell
      exact st.model.separate hp (id ▸ List.mem_map_of_mem (f:=Cell.addr) (kept hz))
  · by_cases prev : p∈(A++B).map Cell.point
    · rw [st.model.loc_old prev]
      exact fun eq => st.model.input.ready.indexed.separate _ prev (eq ▸ List.mem_map_of_mem (f:=Cell.addr) (Retained.side_in st.was))
    · exact fun eq => st.model.newHandle hp prev (eq ▸ st.model.input.ext.keys (Retained.read_live (Retained.payload_old st.model.input.ready (Retained.side_in st.was)).1))

theorem Transition.hand_different {p : Point} (hp : p∈(st.model.A'++st.model.B').map Cell.point) (diff : p≠old.point) :
    st.model.loc p≠locate es old.point := by
  by_cases prev : p∈(A++B).map Cell.point
  · rw [st.model.loc_old prev];exact fun eq => diff (st.model.input.ready.indexed.uniqueHandle _ prev _ (List.mem_map_of_mem (f:=Cell.point) (Retained.side_in st.was)) eq)
  · exact fun eq => st.model.newHandle hp prev (eq ▸ st.model.input.ext.keys (Retained.read_live
      (st.model.input.ready.indexed.refs _ (List.mem_map_of_mem (f:=Cell.point) (Retained.side_in st.was))).2.2.1))

end DCH.Merger.Physical.TwoSource
