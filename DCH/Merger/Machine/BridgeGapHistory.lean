module

public import DCH.Merger.Machine.BridgeGapAtlas
public import DCH.Merger.Machine.BridgeClearSlots

/-! When a replacement starts in separated domains, an untouched old
mixed edge is still the unique gap. If the pivot is one of its ends,
Remove clears the reciprocal marks in both permanent rooms. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.Capture
open PointerMachine FingerTree.Code SourceSplice Overlay
open scoped Classical

theorem gap_owners_split {I : Inputs} {e : Point×Point} (gap : gapPartner I e) {g : Bool}
    (left : e.1∈(I.side g).toFinset) (right : e.2∈(I.side (!g)).toFinset) :
    ∀x∈(I.side g).toFinset,∀y∈(I.side (!g)).toFinset,x.1<y.1 := by
  obtain ⟨rev,x,y,_,last,first,lt⟩ := gap.2.2
  have sep (a) (ma : a∈(I.side rev).toFinset) (b) (mb : b∈(I.side (!rev)).toFinset) := (last _ ma).trans_lt (lt.trans_le (first _ mb))
  by_cases eq : g=rev
  · exact eq ▸ sep
  · have flip : g=(!rev) := by cases g <;> cases rev <;> simp_all
    rw [flip,Bool.not_not] at right;rw [flip] at left
    exact ((sep _ right _ left).not_gt gap.1.2.2.1).elim

theorem pair_cleared {I : Inputs} {src : Bool→List Cell} {edge : Point×Point} {g : Bool} {out inc : Data}
    (arcs : GapRows I src edge g out inc) (gap : gapPartner I edge) {p q : Point}
    (affected : p=edge.1 ∨ p=edge.2) (f : Bool) (owner : q=(if f then edge.1 else edge.2)) (room : Point→Bool→ℕ) :
    room q f∈touched p room (pairData edge out inc p) := by
  have diff : edge.1≠edge.2 := fun eq => gap.1.2.2.1.ne (congrArg Prod.fst eq)
  rcases affected with rfl|rfl <;> cases f <;> subst q <;>
    simp [touched,addresses,pairData,diff,diff.symm,arcs.left,arcs.right]

theorem pair_untouched {edge : Point×Point} {out inc : Data} {p : Point} (left : p≠edge.1) (right : p≠edge.2)
    (room : Point→Bool→ℕ) : touched p room (pairData edge out inc p)=[] := by simp [touched,addresses,pairData,left,right]

theorem gap_survives {I : Inputs} {d p L} (legal : LegalReplace I d p L) (gp : GeneralPosition (I.replace d p L).points)
    (dis : exclusive (I.replace d p L)) {e : Point×Point} (gap : gapPartner I e) (left : e.1≠p) (right : e.2≠p) :
    gapPartner (I.replace d p L) e := by
  let J := I.replace d p L
  have l := upperVertices_subset _ gap.1.1
  have r := upperVertices_subset _ gap.1.2.1
  have adj := adjacent_persists gap.1 legal.union_shrinks (retains_input l left) (retains_input r right)
  have ls (g : Bool) : e.1∈(J.side g).toFinset ↔ e.1∈(I.side g).toFinset := by simpa using retainedSide (p:=p) l left dis g
  have rs (g : Bool) : e.2∈(J.side g).toFinset ↔ e.2∈(I.side g).toFinset := by simpa using retainedSide (p:=p) r right dis g
  have mix : Mixed J.left.toFinset J.right.toFinset e.1 e.2 := by
    change ((e.1∈(J.side false).toFinset ∧ e.1∉(J.side true).toFinset ∧ e.2∈(J.side true).toFinset ∧ e.2∉(J.side false).toFinset) ∨
      (e.1∈(J.side true).toFinset ∧ e.1∉(J.side false).toFinset ∧ e.2∈(J.side false).toFinset ∧ e.2∉(J.side true).toFinset))
    simp only [ls,rs];exact gap.2.1
  exact gap_old_or_event legal.result gp dis adj mix (old_gap_excludes_events legal gp dis gap)

end DCH.Merger.Physical.BridgeCode.Capture
