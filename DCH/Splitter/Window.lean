module

public import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-! An indexed slice keeps an accessor to its original backing, an offset,
and a size. Removing an endpoint changes only those two integers. -/

@[expose] public section
namespace DCH.SplitterJoin

structure Window (α : Type*) where
  read : ℕ → α
  first : ℕ
  size : ℕ

def Window.items {α} (w : Window α) := List.ofFn (fun i : Fin w.size => w.read (w.first+i.val))

theorem Window.from_left {α} (f : ℕ → α) (i n : ℕ) :
    (Window.mk f i (n+1)).items=f i::(Window.mk f (i+1) n).items := by
  unfold items
  rw [List.ofFn_succ]
  simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ]
  congr 2
  funext j
  congr 1
  omega

theorem Window.from_right {α} (f : ℕ → α) (i n : ℕ) :
    (Window.mk f i (n+1)).items=(Window.mk f i n).items++[f (i+n)] := by
  unfold items
  rw [List.ofFn_succ_last]
  rfl

end DCH.SplitterJoin
