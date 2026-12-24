module
public import DCH.Unified.Merger.PhysMergerFinal.Fixed.Damage
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Bracket
import Mathlib.Tactic

/-! On an upper chain the vertices strictly above a supporting line
form an interval. Each orientation consequently admits at most one
transition. A new raw exit gives precisely such a transition. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical

namespace Fixed
open DisjointCoreCreate.Anchors
variable {S V T : Finset Point} {H : Finset Shortcut}
  {τ : Params} {high : Bool} {line : Line}
  {c : PointCertificate S V H} {q : PointCertificate S T H}
  {v : SpliceView} {l r p : Point}


variable {a b u d : Point}

def Switch (high : Bool) (l r a b : Point) : Prop :=
  if high then a.2 ≤ edgeHeight l r a.1 ∧ edgeHeight l r b.1 < b.2
  else edgeHeight l r a.1 < a.2 ∧ b.2 ≤ edgeHeight l r b.1

private theorem incompatible (lt : l.1 < r.1)
    (ab : Adjacent (upperVertices T) a b) (ud : Adjacent (upperVertices T) u d)
    (s : Switch high l r a b) (t : Switch high l r u d) (le : b.1 ≤ u.1) : False := by
  let k : Shortcut := ⟨l,r,lt⟩
  rcases le.eq_or_lt with eq|le
  · obtain rfl := upperVertex_x_injective ab.2.1 ud.1 eq
    cases high
    · exact s.2.not_gt t.1
    exact t.1.not_gt s.2
  cases high
  · exact s.2.not_gt (SpliceView.above_intermediate k ab.2.2.1 le ab.1.1 ud.1.1 ab.2.1 s.1.le t.1.le)
  exact t.1.not_gt (SpliceView.above_intermediate k le ud.2.2.1 ab.2.1.1 ud.2.1.1 ud.1 s.2.le t.2.le)

theorem Switch.unique (lt : l.1 < r.1)
    (ab : Adjacent (upperVertices T) a b) (ud : Adjacent (upperVertices T) u d)
    (s : Switch high l r a b) (t : Switch high l r u d) : a = u ∧ b = d := by
  by_contra ne
  rcases edges_ordered upperVertex_x_injective ab ud (mt Prod.mk.inj ne) with le|le
  · exact incompatible lt ab ud s t le
  exact incompatible lt ud ab t s le

theorem side_iff {w : Loc}
    (lt : (line.a.eval τ).1 < (line.b.eval τ).1) (ok : CorrectSign τ line w) :
    DisjointCoreTwoPhase.Scan.side line w = true ↔
      edgeHeight (line.a.eval τ) (line.b.eval τ) (w.eval τ).1 < (w.eval τ).2 := by
  rw [DisjointCoreTwoPhase.Scan.side_iff ok,heightSign lt]
  exact (mul_pos_iff_of_pos_left (sub_pos.mpr lt)).trans sub_pos

theorem avoids (gp : GeneralPosition (S ∪ T : Finset Point))
    (dis : Disjoint S T) (adj : Adjacent (upperVertices S) l r) (mem : p ∈ T) :
    p.2 ≠ edgeHeight l r p.1 := by
  intro height
  have on_ : OnLine (joinLine l r) p := by
    unfold OnLine joinLine dual
    unfold edgeHeight at height
    linarith
  have left := upperVertices_subset _ adj.1
  have right := upperVertices_subset _ adj.2.1
  rcases gp.triples _ _ (Finset.mem_union_left _ left) _ (Finset.mem_union_left _ right)
      _ (Finset.mem_union_right _ mem) (onLine_join_left ..)
      (onLine_join_right adj.2.2.1.ne) on_ with eq|eq|eq
  · exact adj.2.2.1.ne (congrArg Prod.fst eq)
  · exact Finset.disjoint_left.mp dis left (eq.symm ▸ mem)
  exact Finset.disjoint_left.mp dis right (eq.symm ▸ mem)

theorem switch_of_crossing (lt : a.1 < b.1) (first : p.2 = edgeHeight l r p.1)
    (second : p.2 = edgeHeight a b p.1) (mid : p.1 ∈ Set.Ioo a.1 b.1)
    {x : ℝ} (start : edgeHeight l r x < edgeHeight a b x)
    (dir : if high then p.1 < x else x < p.1) :
    Switch high l r a b := by
  let m := edgeSlope a b - edgeSlope l r
  have delta (y : ℝ) : edgeHeight a b y - edgeHeight l r y = m * (y - p.1) := by
    unfold m edgeHeight
    unfold edgeHeight at first second
    linear_combination first - second
  have pos := sub_pos.mpr start
  rw [delta] at pos
  have lft : a.2 - edgeHeight l r a.1 = m * (a.1 - p.1) := by
    simpa only [show edgeHeight a b a.1 = a.2 by simp [edgeHeight]] using delta a.1
  have rgt : b.2 - edgeHeight l r b.1 = m * (b.1 - p.1) := by
    have eq : edgeHeight a b b.1 = b.2 := by
      unfold edgeHeight edgeSlope
      field_simp [(sub_pos.mpr lt).ne']
      ring
    simpa only [eq] using delta b.1
  cases high
  · have neg := neg_of_mul_pos_left pos (sub_neg.mpr dir).le
    exact ⟨sub_pos.mp (lft.symm ▸ mul_pos_of_neg_of_neg neg (sub_neg.mpr mid.1)),
      sub_nonpos.mp (rgt.symm ▸ (mul_neg_of_neg_of_pos neg (sub_pos.mpr mid.2)).le)⟩
  have hi := pos_of_mul_pos_left pos (sub_pos.mpr dir).le
  exact ⟨sub_nonpos.mp (lft.symm ▸ (mul_neg_of_pos_of_neg hi (sub_neg.mpr mid.1)).le),
    sub_pos.mp (rgt.symm ▸ mul_pos hi (sub_pos.mpr mid.2))⟩

end Fixed
end DCH.Unified.Merger.PhysMergerFinal.Start
