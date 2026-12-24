module

public import DCH.Merger.Machine.CreatedLocators
public import DCH.Merger.Machine.RegisterPacket
public import DCH.Merger.SpliceLocality
import Mathlib.Tactic

/-! Identify every old partner for a legal replacement directly from
the published table. An inserted point in a non-retaining replacement
can occur in the old opposite source only. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Creation
open PointerMachine FingerTree.Code SourceSplice Alignment Register
open scoped Classical

def cells (d : Bool) (A B : List Cell) := if d then B else A

theorem Ready.side_points {m I dir l r A B es} (state : Ready m I dir l r A B es) (d : Bool) :
    (cells d A B).map Cell.point=I.side d := by cases d <;> first | exact state.left | exact state.right

theorem Ready.member_side {m I dir l r A B es} (s : Ready m I dir l r A B es) {e d v}
    (he : e∈es) (occ : e.group.owners.atSide d=some v) : v.point∈I.side d := by
  rw [←s.side_points d]
  apply List.mem_map_of_mem
  change v∈if d then B else A
  rw [←s.side];exact List.mem_filterMap.mpr ⟨e,he,occ⟩

theorem Ready.opposite_entry {m I dir l r A B es} (s : Ready m I dir l r A B es) {d : Bool} {y : Cell}
    (hy : y∈cells (!d) A B) (absent : y.point∉I.side d) :
    Entry m.heap d dir y.point y (locate es y.point) (markWord I.visible es y.point) := by
  obtain ⟨e,he,other,eq,at_⟩ := s.members hy
  obtain ⟨⟨base,valid⟩,back,parent,marked⟩ := s.refs e he
  have empty : e.group.owners.atSide d=none := by
    cases h : e.group.owners.atSide d with
    | none => rfl
    | some q =>
      exact False.elim (absent (((valid.rows d q h).1.trans eq.symm) ▸ s.member_side he h))
  have ownerEq : e.group.owners=owners (!d) y none := by
    cases d <;> cases h : e.group.owners <;> simp [h,Owners.atSide,owners] at empty other ⊢ <;> simp_all
  have baseEq : base=y.base := by
    obtain ⟨b,q,occ,bo⟩ := valid.owned
    rw [ownerEq] at occ
    cases d <;> cases b <;> simp [owners,Owners.atSide] at occ <;> subst q <;> exact bo.symm
  rw [at_]
  exact ⟨by simpa only [←eq,←baseEq,←ownerEq] using valid,back _ y other,parent,eq ▸ marked⟩

def oldAt (I : Inputs) (es : List Item) (ys : List Cell) (q : Cell) : Option Old :=
  (Partners.partner q.point ys).map (fun y => ⟨y,locate es q.point,markWord I.visible es q.point⟩)

theorem oldAt_some {I es ys q o} (h : oldAt I es ys q=some o) :
    o.cell∈ys ∧ o.cell.point=q.point ∧ o.handle=locate es q.point ∧ o.flag=markWord I.visible es q.point := by
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨List.mem_of_find?_eq_some hv,of_decide_eq_true (List.find?_some (p:=fun v : Cell => decide (v.point=q.point)) hv),rfl,rfl⟩

theorem LegalReplace.absent_old {I : Inputs} {d : Bool} {p : Point} {L : List Point} (legal : I.Legal)
    (policy : LegalReplace I d p L) (gone : p∉L) {x : Point} (mem : x∈L) : x∉I.side d := by
  obtain ⟨v,valid,_,_,_,eq⟩ := policy.splice_view legal gone
  exact fun inOld => valid.freshInputs x (eq ▸ mem) (List.mem_toFinset.mpr inOld)

theorem Ready.old_entry {m I dir l r A B es} (state : Ready m I dir l r A B es) {d : Bool} {p : Point} {xs : List Cell} {q : Cell} {o : Old}
    (edit : LegalReplace I d p (xs.map Cell.point)) (gone : p∉xs.map Cell.point) (mem : q∈xs)
    (hit : oldAt I es (cells (!d) A B) q=some o) :
    Entry m.heap d dir q.point o.cell o.handle o.flag := by
  obtain ⟨hy,eq,ha,hf⟩ := oldAt_some hit
  have abs_ := LegalReplace.absent_old state.legal edit gone (List.mem_map_of_mem (f:=Cell.point) mem)
  have en := state.opposite_entry hy (eq ▸ abs_)
  rwa [eq,←ha,←hf] at en

end DCH.Merger.Physical.SharedHandle.Creation
