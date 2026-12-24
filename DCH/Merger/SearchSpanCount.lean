module

public import DCH.Merger.ReverseMarginRead
public import DCH.Merger.ReestablishEnlarge
import Mathlib.Tactic

/-! Proof of the two block positions for a local second pass. The numbers
are indices of a decomposition. No instruction computes them by counting. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay GuardIndex
open scoped Classical
variable {S V T : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S}
  {tab : CandidateTable V} {v : SpliceView} {l r : Point}
local notation "Old" => SiteEnd S V G
variable {a b p q : SiteEnd S V G} {all : Sites table a b} {s : all.Local p q}

def Sites.spans {a b : Old} : Sites table a b → ℕ
  | .done _ => 0
  | .step (.forward ..) tail => tail.spans
  | .step (.reverse ..) tail => 1+tail.spans

theorem Sites.spans_append (s : Sites table a b) (t : Sites table b p) :
    (s.append t).spans=s.spans+t.spans := by
  induction s with
  | done => exact (Nat.zero_add _).symm
  | step c _ ih =>
    cases c <;> simp only [Sites.append,Sites.spans,ih,Nat.add_assoc]

theorem Sites.spans_blocks (s : Sites table a b) (rev : Opposite (K:=K) tab s.bands) :
    s.spans=rev.blocks.length := by
  induction s with
  | done => cases rev; rfl
  | step c tail ih =>
    cases c with
    | forward => cases rev with | forward _ _ more => exact ih more
    | reverse =>
      cases rev with
      | reverse _ _ _ _ _ _ _ more =>
        change 1+tail.spans=more.blocks.length+1
        rw [ih more,Nat.add_comm]

theorem Margin.slots (m : Margin a b) (table : CandidateTable S) :
    (m.sites table).slots=[] := by cases m <;> rfl

theorem Margin.left_count (m : Margin a b) (table : CandidateTable S)
    (lo : v.leftEnd=some l) (outside : a.point.1<l.1) (reached : a=b ∨ l.1<b.point.1) :
    (m.sites table).spans=(inward v false b.point).toNat := by
  cases m with
  | same => rw [outside_left lo outside]; rfl
  | inverted e f w =>
    have test := reached.resolve_left fun eq =>
      w.ne (congrArg (fun u : Old => u.point.1) eq)
    rw [inward_left lo test]
    rfl

theorem Margin.right_count (m : Margin a b) (table : CandidateTable S)
    (hi : v.rightEnd=some r) (outside : r.1<b.point.1) (reached : b=a ∨ a.point.1<r.1) :
    (m.sites table).spans=(inward v true a.point).toNat := by
  cases m with
  | same => rw [outside_right hi outside]; rfl
  | inverted e f w =>
    have test := reached.resolve_left fun eq =>
      w.ne (congrArg (fun u : Old => u.point.1) eq.symm)
    rw [inward_right hi test]
    rfl

theorem Expanded.positions (w : Expanded s)
    (head : Opposite (K:=K) tab w.front.bands) (tail : Opposite (K:=K) tab w.back.bands)
    (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (pre : w.low.point.1<l.1) (post : r.1<w.high.point.1)
    (i : w.low=p ∨ l.1<p.point.1) (j : w.high=q ∨ q.point.1<r.1) :
    s.before.spans=head.blocks.length+(inward v false p.point).toNat ∧
    s.after.spans=(inward v true q.point).toNat+tail.blocks.length := by
  rw [w.prefix_eq,w.suffix_eq,Sites.spans_append,Sites.spans_append,
    w.front.spans_blocks head,w.back.spans_blocks tail,
    w.left.left_count table left pre i,w.right.right_count table right post j]
  exact ⟨rfl,rfl⟩

end DCH.Merger.Historical
