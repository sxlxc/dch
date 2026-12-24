module

public import DCH.Parametric.BlockReport

/-! A search among chunks retrieves the leaf and both neighboring
chunk records in one 2–3-tree descent using cached extreme leaves. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer

open Kinetic ChainTree Cslib.Algorithms.Lean

structure Neighbors3 (α : Type) where
  before : Option α
  center : α
  after_ : Option α

def focus3 {α} (test : α → Bool) : {h : ℕ} → ChainTree.Tree α h → Neighbors3 α
  | 0, a => ⟨none,a,none⟩
  | _+1, t =>
    let choice := choose (fun c => test (last c)) t.children
    let z := focus3 test choice.child
    ⟨z.before.or (choice.outside.before.getLast?.map last),z.center,
      z.after_.or (choice.outside.after_.head?.map first)⟩

theorem contents_first {α h} (ts : List (ChainTree.Tree α h)) :
    (contents ts).head? = ts.head?.map first := by
  cases ts with
  | nil => rfl
  | cons t ts =>
    change (items t++contents ts).head? = some (first t)
    rw [List.head?_append,show (items t).head? = some (first t) from (level α h).first_ok t]
    rfl

theorem focus3_spec {α} (test : α → Bool) : ∀ {h} (t : ChainTree.Tree α h),
    ∃ l r, items t = l++findLeaf test t::r ∧
      focus3 test t = ⟨l.getLast?,findLeaf test t,r.head?⟩ := by
  intro h; induction h with
  | zero => intro a; exact ⟨[],[],rfl,rfl⟩
  | succ h ih =>
    intro t; let pick := choose (fun s => test (last s)) t.children
    obtain ⟨l,r,items',cur⟩ := ih pick.child
    refine ⟨contents pick.outside.before++l,r++contents pick.outside.after_,?_,?_⟩
    · change contents t.children.list = _ ++ findLeaf test pick.child :: _
      rw [pick.equation]
      simp only [contents,List.flatMap_append,List.flatMap_cons,List.append_assoc]
      change _++(items pick.child++_) = _
      rw [items']; simp [List.append_assoc]
    · change Neighbors3.mk ( (focus3 test pick.child).before.or _) _ ((focus3 test pick.child).after_.or _) = _
      rw [cur,List.getLast?_append,Threaded.contents_last,List.head?_append,contents_first]
      rfl

/-- The local edit may test up to two child boundaries and read the two
cached extremes of adjoining siblings at each internal node. -/
def focusCall {α} (test : α → Bool) (s : Option (Root α)) : TimeM ℕ (Option (Neighbors3 α)) :=
  match s with
  | none => ⟨none,1⟩
  | some t => ⟨some (focus3 test t.tree),8*t.height+1⟩

theorem focus_cost {α} (test : α → Bool) (s : Option (Root α)) :
    (focusCall test s).time ≤ 8*(sequence s).length.log2+1 := by
  cases s with
  | none => exact le_rfl
  | some t =>
    have lim := (size_bounds t.tree).1
    have hl : t.height ≤ (items t.tree).length.log2 := by
      rw [Nat.log2_eq_log_two]; exact Nat.le_log_of_pow_le (by decide) lim
    change 8*t.height+1 ≤ 8*(items t.tree).length.log2+1
    omega

end DCH.Parametric.Outer
