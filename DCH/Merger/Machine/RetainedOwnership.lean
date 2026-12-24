module

public import DCH.Merger.Machine.RetainedHistory
import Mathlib.Tactic

/-! Retained replacement preserves every public union record, including
both references when the replaced point occurs on both sources. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Retained
open PointerMachine FingerTree.Code SourceSplice Alignment Register Creation
open scoped Classical

theorem partner_map (old x : Cell) (p : Point) (xs : List Cell) :
    Partners.partner p (xs.map (change old x))=(Partners.partner p xs).map (change old x) := by
  induction xs with
  | nil => rfl
  | cons v vs ih => by_cases h : v.point=p <;> simp_all [Partners.partner,List.find?]

theorem side_changed (old x : Cell) (A B : List Cell) (d : Bool) :
    cells d (A.map (change old x)) (B.map (change old x))=(cells d A B).map (change old x) := by cases d <;> rfl

theorem occ_map (old x : Cell) (A B : List Cell) (p : Point) (d : Bool) :
    (occurrences (A.map (change old x)) (B.map (change old x)) p).atSide d=
      ((occurrences A B p).atSide d).map (change old x) := by rw [occurrence_side,occurrence_side,side_changed,partner_map]

structure Done (s m n : Memory) (I : Inputs) (dir l r : ℕ) (A B : List Cell) (es : List Item)
    (d : Bool) (old x : Cell) (b : ℕ) (c : Cell) : Prop extends Context s m I dir l r A B es d old x where
  former : Valid m.heap (locate es old.point) old.point b (owners d old (opposite d A B old))
  choice : preferred (ownership d old x (opposite d A B old)) b=some c
  heap : n.heap=finalHeap m.heap d (locate es old.point) b old x (opposite d A B old)
  current : Valid n.heap (locate es old.point) old.point c.base (ownership d old x (opposite d A B old))

variable {s m n : Memory} {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {d : Bool} {old x : Cell} {b : ℕ} {c : Cell}
variable (st : Done s m n I dir l r A B es d old x b c)
include st

theorem Done.read {i : ℕ} {f : Fin 9} {v : Word} (prior : FingerTree.Code.read s.heap i f=some v)
    (base : Rebase.keepBase old x (guard (opposite d A B old)) ∨ i≠old.base)
    (source : i≠old.addr ∨ f≠0) (hand : i≠locate es old.point ∨ f≠0) : FingerTree.Code.read n.heap i f=some v := by
  rw [st.heap,final_read st.choice _ _ (fun eq => st.fresh (eq ▸ read_live prior)) base source hand]
  exact Extends.read st.oldHeap prior

theorem Done.occ_target :
    occurrences (A.map (change old x)) (B.map (change old x)) old.point=ownership d old x (opposite d A B old) := by
  have otherChange : (opposite d A B old).map (change old x)=opposite d A B old := by
    cases hp : opposite d A B old with
    | none => rfl
    | some v => simp [change,other_apart st.ready st.mem hp]
  have eq (t : Bool) := occ_map old x A B old.point t
  simp only [occurrence_old st.ready st.mem] at eq
  have sides (t : Bool) : (occurrences (A.map (change old x)) (B.map (change old x)) old.point).atSide t=
      (ownership d old x (opposite d A B old)).atSide t := by
    rw [eq]
    generalize hh : opposite d A B old=o at otherChange ⊢
    cases d <;> cases t <;> simp_all [ownership,owners,Owners.atSide,change]
  exact congrArg₂ Owners.mk (sides false) (sides true)

theorem Done.source_read {z : Cell} (hz : z∈A++B) {f : Fin 9} {w : Word} (nz : f≠0)
    (source : FingerTree.Code.read s.heap z.addr f=some w) : FingerTree.Code.read n.heap z.addr f=some w :=
  st.read source (.inr (base_not_shell (payload_old st.ready (side_in st.mem)).2 (payload_old st.ready hz)).symm)
    (.inr nz) (.inr nz)

theorem Done.refs {p : Point} (hp : p∈(A++B).map Cell.point) :
    let o := occurrences (A.map (change old x)) (B.map (change old x)) p
    let a := locate es p
    (∃ base,Valid n.heap a p base o) ∧ Backlinks n.heap a o ∧
      FingerTree.Code.read n.heap a 8=some (.ptr dir) ∧
      FingerTree.Code.read n.heap a 2=some (if p∈I.visible then Word.ptr a else .nil) := by
  obtain ⟨⟨base,va⟩,back,parent,mark⟩ := st.ready.indexed.refs _ hp
  have oldPay := payload_old st.ready (side_in st.mem)
  have keepHandle := (Retire.base_away va.toFields oldPay.2).symm
  have notShell : locate es p≠old.addr := fun eq => st.ready.indexed.separate _ hp (eq ▸ List.mem_map_of_mem (f:=Cell.addr) (side_in st.mem))
  have member (t : Bool) (v : Cell) (oc : (occurrences A B p).atSide t=some v) : v∈A++B :=
    side_in (List.mem_of_find?_eq_some ((occurrence_side A B p t) ▸ oc))
  refine ⟨?_,?_,st.read parent (.inr keepHandle) (.inr (by decide)) (.inr (by decide)),
      st.read mark (.inr keepHandle) (.inr (by decide)) (.inr (by decide))⟩
  · by_cases same : p=old.point
    · subst p;exact ⟨_,st.occ_target ▸ st.current⟩
    have sep : locate es p≠locate es old.point := fun eq => same (st.ready.indexed.uniqueHandle _ hp _
      (List.mem_map_of_mem (f:=Cell.point) (side_in st.mem)) eq)
    have stays (t : Bool) (z : Cell) (oc : (occurrences A B p).atSide t=some z) : z.addr≠old.addr :=
      fun eq => same ((va.rows t z oc).1.symm.trans (shell_same (va.rows t z oc).2 oldPay eq))
    have sides (t : Bool) : (occurrences (A.map (change old x)) (B.map (change old x)) p).atSide t=(occurrences A B p).atSide t := by
      rw [occ_map]
      cases h : (occurrences A B p).atSide t with
      | none => rfl
      | some v => simp [change,stays t v h]
    have eq := congrArg₂ Owners.mk (sides false) (sides true)
    rw [show occurrences (A.map (change old x)) (B.map (change old x)) p=occurrences A B p from eq]
    refine ⟨base,⟨⟨st.read va.primary (.inr keepHandle) (.inl notShell) (.inl sep),fun t =>
      st.read (va.shell t) (.inr keepHandle) (.inl notShell) (.inl sep)⟩,va.owned,?_⟩⟩
    intro t z oc
    obtain ⟨pt,row,br⟩ := va.rows t z oc
    have addr : z.addr≠locate es old.point := by
      intro eq
      exact st.ready.indexed.separate _ (List.mem_map_of_mem (f:=Cell.point) (side_in st.mem)) (eq ▸ List.mem_map_of_mem (f:=Cell.addr) (member t z oc))
    have baseDiff : z.base≠old.base := fun eq => same (pt.symm.trans (base_same br oldPay.2 eq))
    have field (f : Fin 9) : FingerTree.Code.read n.heap z.base f=FingerTree.Code.read s.heap z.base f := by
      obtain ⟨rr,lk,rx,ry⟩ := br
      have pre : FingerTree.Code.read s.heap z.base f=some (rr f) := by simp [FingerTree.Code.read,lk]
      exact (st.read pre (.inr baseDiff) (.inl (base_not_shell (show Base s.heap z from ⟨rr,lk,rx,ry⟩) oldPay))
        (.inl (Retire.base_away st.former.toFields ((extend_patch st.oldHeap).base ⟨rr,lk,rx,ry⟩)))).trans pre.symm
    exact ⟨pt,st.read row (.inr (base_not_shell oldPay.2 ⟨row,br⟩).symm) (.inl (stays t z oc)) (.inl addr),
      base_copy br (fun f _ => field f)⟩
  · intro t z oc
    rw [occ_map] at oc
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp oc
    simpa only [change_addr] using st.source_read (member t v hv) (by decide : (2 : Fin 9)≠0) (back t v hv)

end DCH.Merger.Physical.SharedHandle.Retained
