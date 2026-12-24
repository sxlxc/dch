module

public import DCH.Merger.LostEqualitySlots
import Mathlib.Tactic

/-! A lost equality of a reversed streak excludes an entire prefix or
suffix of the opposite source from new common vertices. The opposite
edge fields of that very record are search fingers before registration. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.LostEquality
open Set Overlay Historical GuardIndex
open scoped Classical

theorem common_above {S V T : Finset Point} {G : Finset Shortcut} {p : Point}
    (cuts : ∀k∈G,k.Local (upperClosure S) (upperClosure V)) (shrinks : upperClosure T⊆upperClosure V)
    (new_ : p∈upperClosure T) (old : p∈upperVertices S) :
    roof (UpperChain S) p.1≤roof (UpperChain (discretize V G)) p.1 := by
  have raw := shrinks new_
  have safe : p∈clippedRegion (upperClosure V) G := by
    refine mem_clippedRegion.mpr ⟨raw,fun k hk => ?_⟩
    by_contra! high
    rcases cuts k hk p old.1 p raw rfl high.le with bad|bad
    · exact high.asymm bad
    · exact high.not_ge bad.1
  rw [←discretize_exact] at safe
  exact (RoofSite.vertex_height old).symm.le.trans (closure_iff_roof.mp safe).2

theorem shared_past {S V T : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
    {a b : SiteEnd S V G} (archive : Sites table a b)
    (faces : EdgeEquality S V G→Option (Point × Point)) (valid : ∀e,Facing e (faces e))
    {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (cuts : ∀k∈G,k.Local (upperClosure S) (upperClosure V)) (shrinks : upperClosure T⊆upperClosure V)
    (d : Bool) {e : EdgeEquality S V G} (saved : (⟨v.old,d,e⟩ : Entry _)∈rows faces archive)
    {q : Point} (fresh : q∈v.fresh) (other : q∈upperVertices S) :
    if d then q.1≤e.l.1 else e.r.1≤q.1 := by
  have new_ := (edit.after.vertices q).mp (by simp [SpliceView.newList,fresh])
  have clean := common_above cuts shrinks new_.1 other
  have width := edit.fresh_column q fresh
  cases d with
  | false =>
    obtain ⟨lo,hi,_,_,inside,eq,neg⟩ := span_of_row faces valid archive saved (edit.old_left_link left)
    have ehi : e=hi := eq
    subst hi
    have le : e.point.1≤q.1 := le_of_not_gt (fun bad => (neg _ ⟨inside.1.trans (width.1 _ left),bad⟩).not_ge clean)
    exact e.edge.2.2.2 q other (e.column.1.trans_le le)
  | true =>
    obtain ⟨lo,hi,_,_,inside,eq,neg⟩ := span_of_row faces valid archive saved (edit.old_right_link right)
    have elo : e=lo := eq
    subst lo
    have le : q.1≤e.point.1 := le_of_not_gt (fun bad => (neg _ ⟨bad,(width.2 _ right).trans inside.2⟩).not_ge clean)
    exact le_of_not_gt (fun bad => (e.edge.2.2.2 q other bad).not_gt (le.trans_lt e.column.2))

end DCH.Merger.LostEquality
