module

public import DCH.FingerTree.Split
import Mathlib.Tactic

/-! A split climbs until the node on its finger path is an extreme at that
level. The remainder of the extreme path belongs to one output. Endpoint
flags describe the absent left or right level link in one record read. -/

@[expose] public section
namespace DCH.FingerTree
variable {α : Type*} {h : ℕ}

def Forest.size (xs : List (Tree α h)) := (xs.flatMap Tree.items).length

theorem Forest.size_lower (xs : List (Tree α h)) (hne : xs ≠ []) : 2^h ≤ size xs := by
  cases xs with
  | nil => contradiction
  | cons a tail =>
    have := a.leaves
    simp only [size,List.flatMap_cons,List.length_append]
    omega

theorem Path.outside_lower (s : Side) (p : Path α h) (hne : ¬ p.extreme s) :
    2^h ≤ (match s with | .left => p.before | .right => p.after).length := by
  induction p with
  | top => exact False.elim (hne True.intro)
  | @up h l r hs out ih =>
    cases s with
    | left =>
      change 2^h ≤ (out.before++l.flatMap Tree.items).length
      rw [List.length_append]
      by_cases empty : l = []
      · have hh := ih (fun he => hne ⟨empty,he⟩)
        change 2^(h+1) ≤ out.before.length at hh
        rw [pow_succ] at hh
        omega
      · have hh := Forest.size_lower l empty
        change 2^h ≤ (l.flatMap Tree.items).length at hh
        omega
    | right =>
      change 2^h ≤ (r.flatMap Tree.items++out.after).length
      rw [List.length_append]
      by_cases empty : r = []
      · have hh := ih (fun he => hne ⟨empty,he⟩)
        change 2^(h+1) ≤ out.after.length at hh
        rw [pow_succ] at hh
        omega
      · have hh := Forest.size_lower r empty
        change 2^h ≤ (r.flatMap Tree.items).length at hh
        omega

/-- For a finger at this frame, the two flags are read from its two level
links. Ancestor frames carry their own flags. -/
inductive Marked {α : Type*} : {h : ℕ} → Path α h → Type _
  | top {h : ℕ} : Marked (.top : Path α h)
  | up {h : ℕ} {l r : List (Tree α h)} {hs : 1 ≤ l.length+r.length ∧ l.length+r.length ≤ 3} {out : Path α (h+1)} (outer : Marked out) (left right : Bool)
      (left_ok : left = true ↔ (Path.up l r hs out).extreme .left)
      (right_ok : right = true ↔ (Path.up l r hs out).extreme .right) :
      Marked (Path.up l r hs out)

def Marked.extreme {p : Path α h} : Marked p → Side → Bool
  | .top, _ => true
  | .up _ left _ _ _, .left => left
  | .up _ _ right _ _, .right => right

theorem Marked.extreme_ok {p : Path α h} (m : Marked p) (s : Side) :
    m.extreme s = true ↔ p.extreme s := by
  cases m with
  | top => cases s <;> exact iff_of_true rfl True.intro
  | up d a b ha hb => cases s <;> assumption

/-- The two endpoint flags of a child are local functions of its parent's
endpoint flags and its position among at most four children. -/
def Marked.frame {out : Path α (h+1)} (m : Marked out) (l r : List (Tree α h))
    (hs : 1 ≤ l.length+r.length ∧ l.length+r.length ≤ 3) : Marked (.up l r hs out) :=
  .up m (l.isEmpty && m.extreme .left) (r.isEmpty && m.extreme .right)
    (by simp [Path.extreme,m.extreme_ok]) (by simp [Path.extreme,m.extreme_ok])

def mark {h : ℕ} (p : Path α h) : Marked p :=
  match p with
  | .top => .top
  | .up l r hs out => (mark out).frame l r hs

/-- Number of upward steps until the path is extreme at one side. -/
def cutHeight {h : ℕ} {p : Path α h} : Marked p → ℕ
  | .top => 0
  | .up out left right _ _ => if left || right then 0 else cutHeight out+1

theorem cutHeight_bound {p : Path α h} (m : Marked p) (before after : ℕ)
    (hl : p.before.length ≤ before) (hr : p.after.length ≤ after)
    (heading : h ≤ (min before after).log2+1) :
    h+cutHeight m ≤ (min before after).log2+1 := by
  induction m with
  | top => simpa [cutHeight] using heading
  | @up h l r hs out m left right l_ok r_ok ih =>
    simp only [cutHeight]
    split
    next => simpa using heading
    next miss =>
      have hlno : ¬ (Path.up l r hs out).extreme .left := by
        intro h; simp [(l_ok.mpr h)] at miss
      have hrno : ¬ (Path.up l r hs out).extreme .right := by
        intro h; simp [(r_ok.mpr h)] at miss
      have lowL := Path.outside_lower .left (.up l r hs out) hlno
      have lowR := Path.outside_lower .right (.up l r hs out) hrno
      have hd : 2^h ≤ min before after := le_min (lowL.trans hl) (lowR.trans hr)
      have hp : 0 < 2^h := by positivity
      have hlog := (Nat.le_log2 (by omega : min before after ≠ 0)).mpr hd
      have hleft : out.before.length ≤ before := by
        simp only [Path.before,List.length_append] at hl; omega
      have hright : out.after.length ≤ after := by
        simp only [Path.after,List.length_append] at hr; omega
      have := ih hleft hright (by omega)
      omega

theorem leafCutHeight (p : Path α 0) (m : Marked p) :
    cutHeight m ≤ (min p.before.length p.after.length).log2+1 := by
  simpa using cutHeight_bound m _ _ le_rfl le_rfl (by omega)

end DCH.FingerTree
