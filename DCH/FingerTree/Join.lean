module

public import DCH.FingerTree.Delete
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-! Join two trees by ascending the taller tree's near endpoint finger to
the height of the shorter root, then inserting that root as an adjacent
subtree. The unchanged exterior zipper retains the rest of the taller tree. -/

@[expose] public section
namespace DCH.FingerTree
variable {α : Type*}

inductive Side | left | right

def Path.depth {h} : Path α h → ℕ
  | .top => 0
  | .up _ _ _ out => out.depth+1

def Path.extreme {h} (side : Side) (p : Path α h) : Prop :=
  match p with
  | .top => True
  | .up l r _ out => (match side with | .left => l = [] | .right => r = []) ∧ out.extreme side

def Side.adjoin (side : Side) (new old : List α) :=
  match side with | .left => new ++ old | .right => old ++ new

theorem Path.fill_extreme {h} (side : Side) (p : Path α h) (he : p.extreme side)
    (new old : List α) : p.fill (side.adjoin new old) = side.adjoin new (p.fill old) := by
  induction p generalizing old with
  | top => rfl
  | up l r hs out ih =>
    obtain ⟨hb,ht⟩ := he
    cases side with
    | left =>
      change l = [] at hb
      subst l
      simpa [Path.fill,Side.adjoin,List.append_assoc] using ih ht (old++r.flatMap Tree.items)
    | right =>
      change r = [] at hb
      subst r
      simpa [Path.fill,Side.adjoin,List.append_assoc] using ih ht (l.flatMap Tree.items++old)

structure Rise {α} (s : Cursor α) (n : ℕ) (side : Side) where
  cursor : Cursor α
  raised : cursor.height = s.height+n
  items : cursor.items = s.items
  credit : cursor.credit = s.credit
  extreme : cursor.path.extreme side

structure ParentRise {α} (s : Cursor α) (side : Side) extends Rise s 1 side where
  depth : cursor.path.depth+1 = s.path.depth

def parentStep {h : ℕ} (side : Side) (focus : Tree α h) (l r : List (Tree α h))
    (hs : 1 ≤ l.length+r.length ∧ l.length+r.length ≤ 3) (out : Path α (h+1))
    (he : (Path.up l r hs out).extreme side) :
    ParentRise (⟨h,focus,.up l r hs out⟩ : Cursor α) side := by
  let cs := l++[focus]++r
  have hcs : cs.length = l.length+r.length+1 := by simp [cs]; omega
  let par := Tree.node cs (by rw [hcs]; omega)
  let step : Cursor α := ⟨h+1,par,out⟩
  exact ⟨⟨step,rfl,by simp [step,par,cs,Cursor.items,Tree.node,Tree.items,Path.fill,List.append_assoc],
    by change out.credit+(degreeCredit cs.length+(cs.map Tree.credit).sum) =
         degreeCredit (l.length+r.length+1) + (l.map Tree.credit).sum + (r.map Tree.credit).sum +
           out.credit + focus.credit
       rw [hcs]; simp [cs]; omega,he.2⟩,rfl⟩

/-- Each step reads a single ancestor frame of arity at most four. -/
def rise (side : Side) (n : ℕ) (s : Cursor α) (hn : n ≤ s.path.depth)
    (he : s.path.extreme side) : Rise s n side :=
  match n with
  | 0 => ⟨s,rfl,rfl,rfl,he⟩
  | n+1 =>
    match s with
    | ⟨_,focus,.top⟩ => False.elim (by simp [Path.depth] at hn)
    | ⟨h,focus,.up l r hs out⟩ =>
      let step := parentStep side focus l r hs out he
      let z := rise side n step.cursor (by have hd := step.depth; omega) step.extreme
      ⟨z.cursor,by have ha := z.raised; have hb := step.raised; omega,
        z.items.trans step.items,z.credit.trans step.credit,z.extreme⟩

theorem Tree.leaves (h : ℕ) (s : Tree α h) : 2^h ≤ s.items.length := by
  induction h with
  | zero => exact Nat.le_refl _
  | succ h ih =>
    obtain ⟨xs,ha⟩ := s
    cases xs with
    | nil => simp at ha
    | cons a tail =>
      cases tail with
      | nil => simp at ha
      | cons b rest =>
        have h1 := ih a
        have h2 := ih b
        change 2^(h+1) ≤ (a.items ++ (b.items ++ rest.flatMap Tree.items)).length
        simp only [List.length_append,pow_succ]
        omega

/-- A nonempty tree exposes its root and a chosen extreme leaf path. Its
preexisting endpoint path is the starting finger for the join. -/
structure EndView (α : Type*) (side : Side) where
  height : ℕ
  root : Tree α height
  leaf : α
  path : Path α 0
  extreme : path.extreme side
  depth : path.depth = height
  items : path.fill [leaf] = root.items
  credit : path.credit = root.credit

def insertRoot (side : Side) {h : ℕ} (path : Path α h) (big small : Tree α h) : Cursor α × ℕ :=
  match side with
  | .left => grow path small big
  | .right => grow path big small

theorem insertRoot_spec (side : Side) {h : ℕ} (path : Path α h) (big small : Tree α h)
    (he : path.extreme side) :
    (insertRoot side path big small).1.items = side.adjoin small.items (path.fill big.items) ∧
    (insertRoot side path big small).2 + (insertRoot side path big small).1.credit ≤
      path.credit+big.credit+small.credit+3 := by
  rw [← path.fill_extreme side he small.items big.items]
  cases side with
  | left =>
    obtain ⟨hi,hp⟩ := grow_spec path small big
    exact ⟨hi,by change (grow path small big).2 + (grow path small big).1.credit ≤ _; omega⟩
  | right => exact grow_spec path big small

theorem Tree.castItems {i j : ℕ} (eq : i = j) (s : Tree α i) :
    (eq ▸ s : Tree α j).items = s.items := by subst j; rfl

theorem Tree.castCredit {i j : ℕ} (eq : i = j) (s : Tree α i) :
    (eq ▸ s : Tree α j).credit = s.credit := by subst j; rfl

/-- Given the taller tree's near extreme leaf and the shorter tree's cached
root, this uses at most the shorter height in upward steps before balancing. -/
def attach (side : Side) (big : EndView α side) {h} (small : Tree α h) (hb : h ≤ big.height) :
    {r : Cursor α × ℕ // r.1.items = side.adjoin small.items big.root.items ∧
      r.2+r.1.credit ≤ big.root.credit+small.credit+h+3} :=
  let s : Cursor α := ⟨0,.leaf big.leaf,big.path⟩
  let a := rise side h s (big.depth ▸ hb) big.extreme
  have he : a.cursor.height = h := a.raised.trans (Nat.zero_add _)
  let graft : Tree α a.cursor.height := he.symm ▸ small
  have hitems : graft.items = small.items := Tree.castItems he.symm small
  have hcredit : graft.credit = small.credit := Tree.castCredit he.symm small
  let r := insertRoot side a.cursor.path a.cursor.focus graft
  have hs := insertRoot_spec side a.cursor.path a.cursor.focus graft a.extreme
  ⟨(r.1,r.2+h),by
    refine ⟨?_,?_⟩
    · apply hs.1.trans
      rw [hitems]
      change side.adjoin small.items a.cursor.items = _
      rw [a.items]
      exact congrArg (side.adjoin small.items) big.items
    · have hp := hs.2
      change r.2+r.1.credit ≤ a.cursor.credit+graft.credit+3 at hp
      have hh := a.credit
      change a.cursor.credit = big.path.credit + 0 at hh
      have := big.credit
      change r.2+h+r.1.credit ≤ _
      omega⟩

/-- Whole-tree join cost in amortized local steps. Both extremal views are
preexisting handles; the height comparison chooses which smaller root to use. -/
def join (left : EndView α .right) (right : EndView α .left) :
    {r : Cursor α × ℕ // r.1.items = left.root.items++right.root.items ∧
      r.2 + r.1.credit ≤ left.root.credit+right.root.credit+
        (min left.root.items.length right.root.items.length).log2+3} := by
  have hl := Tree.leaves left.height left.root
  have hr := Tree.leaves right.height right.root
  have ha : 2^(min left.height right.height) ≤ min left.root.items.length right.root.items.length :=
    le_min ((Nat.pow_le_pow_right (by decide) (min_le_left ..)).trans hl)
      ((Nat.pow_le_pow_right (by decide) (min_le_right ..)).trans hr)
  have hp : 0 < 2^(min left.height right.height) := by positivity
  have hh := (Nat.le_log2 (by omega : min left.root.items.length right.root.items.length ≠ 0)).mpr ha
  if he : left.height ≤ right.height then
    let z := attach .left right left.root he
    exact ⟨z.val,z.property.1,by have := z.property.2; rw [min_eq_left he] at hh; omega⟩
  else
    have hr' := le_of_not_ge he
    let z := attach .right left right.root hr'
    exact ⟨z.val,z.property.1,by have := z.property.2; rw [min_eq_right hr'] at hh; omega⟩

end DCH.FingerTree
