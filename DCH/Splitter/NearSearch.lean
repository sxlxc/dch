module

public import DCH.FingerTree.Locate
public import DCH.Splitter.Interface
import Mathlib.Tactic

/-! Protected search by simultaneous ascents from the two endpoints of a
level-linked (2,4)-tree. A test at the last leaf under the left finger or just
before the first leaf under the right finger either finishes or chooses a
bounded-height subtree. Shrinking colors preserve both rank guards. -/

@[expose] public section
namespace DCH.SplitterTree
open FingerTree ProtectedSearch

variable {ι α : Type*} {t : Links ι α} {L : Layout t}

structure Guards (c : ProtectedColoring L.n) where
  left : ι
  right : ι
  depth : ℕ
  lheight : L.height left = depth
  rheight : L.height right = depth
  first : L.start left = 0
  last : L.stop right = L.n
  lo : ℕ
  hi : ℕ
  bracket : Valid c lo hi
  leftReach : lo ≤ L.stop left+1
  rightReach : L.start right ≤ hi+1

def Guards.shrinks {c d : ProtectedColoring L.n} (s : Guards c) (hm : c.Shrinks d) : Guards d :=
  {s with bracket := s.bracket.shrinks hm}

structure NodeBracket (c : ProtectedColoring L.n) where
  node : ι
  lo : ℕ
  hi : ℕ
  bracket : Valid c lo hi
  left : L.start node ≤ lo
  right : hi ≤ L.stop node

inductive Choice (c : ProtectedColoring L.n) (depth lo hi : ℕ)
  | found (i : ℕ) (uncolored : c.Uncolored i) (near : lo ≤ i ∧ i ≤ hi+1)
  | pause (covered : ∀ i, ¬ c.Uncolored i)
  | node (b : NodeBracket c) (level : L.height b.node = depth) (nested : lo ≤ b.lo ∧ b.hi ≤ hi)
  | next (s : Guards c) (level : s.depth = depth+1)
      (size : 2^depth ≤ s.lo ∧ 2^depth ≤ L.n-s.hi) (nested : lo ≤ s.lo ∧ s.hi ≤ hi)

def leftBoundary {c : ProtectedColoring L.n} (s : Guards c) := max s.lo (min (L.stop s.left) s.hi)
def rightBoundary {c : ProtectedColoring L.n} (s : Guards c) := min s.hi (max s.lo (L.start s.right))

/-- One move reads at most four colors. Clamped extreme comparisons may
repeat a retained guard instead of accessing a leaf by rank. -/
def choose {c : ProtectedColoring L.n} (s : Guards c) : Choice c s.depth s.lo s.hi :=
  let a := leftBoundary s
  let b := rightBoundary s
  have ha : s.lo ≤ a ∧ a ≤ s.hi := ⟨le_max_left ..,max_le s.bracket.ordered (min_le_right ..)⟩
  have hb : s.lo ≤ b ∧ b ≤ s.hi := ⟨le_min s.bracket.ordered (le_max_left ..),min_le_left ..⟩
  have left := probe_spec s.bracket ha.1 ha.2
  match hl : probe c.inspect a with
  | .found i => .found i (by rw [hl] at left; exact left.1) (by rw [hl] at left; rcases left.2 with rfl|rfl <;> omega)
  | .suspend => .pause (by simpa only [hl] using left)
  | .left =>
    have hx : s.lo < a ∧ Valid c s.lo (a-1) := by simpa only [hl] using left
    .node ⟨s.left,s.lo,a-1,hx.2,by rw [s.first]; omega,by dsimp [a,leftBoundary] at *; have := s.leftReach; omega⟩ s.lheight ⟨le_rfl,by change a-1 ≤ s.hi; omega⟩
  | .right =>
    have hx : a < s.hi ∧ Valid c (a+1) s.hi := by simpa only [hl] using left
    have ra : L.stop s.left ≤ a := by dsimp [a,leftBoundary] at *; omega
    let b' := max (a+1) b
    have h₁ : a+1 ≤ b' := le_max_left ..
    have h₂ : b' ≤ s.hi := max_le (by omega) hb.2
    have second := probe_spec hx.2 h₁ h₂
    match hr : probe c.inspect b' with
    | .found i => .found i (by rw [hr] at second; exact second.1) (by rw [hr] at second; rcases second.2 with rfl|rfl <;> omega)
    | .suspend => .pause (by simpa only [hr] using second)
    | .right =>
      have hh : b' < s.hi ∧ Valid c (b'+1) s.hi := by simpa only [hr] using second
      .node ⟨s.right,b'+1,s.hi,hh.2,by
        have := s.rightReach; dsimp [b',b,rightBoundary] at *; omega,
        by rw [s.last]; exact s.bracket.bounded⟩ s.rheight ⟨by change s.lo ≤ b'+1; omega,le_rfl⟩
    | .left =>
      have hh : a+1 < b' ∧ Valid c (a+1) (b'-1) := by simpa only [hr] using second
      have rb : b' ≤ L.start s.right := by
        dsimp [b',b,rightBoundary] at *
        omega
      have below : s.depth < L.rootHeight := by
        have le := L.hbound s.left
        rw [s.lheight] at le
        by_contra! ge
        have eq := L.rootCovers s.left (by rw [s.lheight]; omega)
        have bound := s.bracket.bounded
        omega
      let l := t.parent s.left
      let r := t.parent s.right
      have lh : L.height l = s.depth+1 := (L.ascends _ (s.lheight ▸ below)).trans (congrArg (·+1) s.lheight)
      have rh : L.height r = s.depth+1 := (L.ascends _ (s.rheight ▸ below)).trans (congrArg (·+1) s.rheight)
      have growL := (L.extreme_growth s.left (s.lheight ▸ below)).1 s.first
      have growR := (L.extreme_growth s.right (s.rheight ▸ below)).2 s.last
      have widenL : a+1 ≤ L.stop l+1 := by
        have safe : a ≤ L.stop s.left+1 := by dsimp [a,leftBoundary]; have := s.leftReach; omega
        change a+1 ≤ L.stop (t.parent s.left)+1
        omega
      have widenR : L.start r ≤ b'-1+1 := by
        have safe : L.start s.right ≤ b'+1 := by dsimp [b',b,rightBoundary]; have := s.rightReach; omega
        change L.start (t.parent s.right) ≤ _
        omega
      .next ⟨l,r,s.depth+1,lh,rh,by
          change L.start (t.parent s.left) = 0
          have := (L.contains s.left).1
          have := s.first
          omega,by
          change L.stop (t.parent s.right) = L.n
          have := (L.contains s.right).2
          have := L.bounded (t.parent s.right)
          have := s.last
          omega,a+1,b'-1,hh.2,widenL,widenR⟩ rfl (by
            have leftSize := L.width s.left
            have rightSize := L.width s.right
            rw [s.lheight,s.first,Nat.sub_zero] at leftSize
            rw [s.rheight,s.last] at rightSize
            change 2^s.depth ≤ a+1 ∧ 2^s.depth ≤ L.n-(b'-1)
            omega) ⟨by change s.lo ≤ a+1; omega,by change b'-1 ≤ s.hi; omega⟩

end DCH.SplitterTree
