module

public import DCH.IntervalTree.SplitBudget
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-! A multiway endpoint node has a binary comparison tree among its
children. The midpoint between two distinct adjacent real keys is a
separator in their open gap. The search and the secondary layout use
the same comparison records. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BTree

inductive Page (α : Type*) (β : Type*)
  | tip (child : β)
  | fork (cut : α) (left right : Page α β)

namespace Page
variable {α β ν : Type*}

def entries : Page α β → List β
  | .tip b => [b]
  | .fork _ l r => l.entries ++ r.entries

def height : Page α β → ℕ
  | .tip _ => 0
  | .fork _ l r => 1+max l.height r.height

/-- The builder uses the last child of the left page and first of the
right page to form each split key. The fallback is used only on empty
or truncated inputs; build_entries excludes those for a nonempty node. -/
def build (key : β → β → α) (fallback : β) : ℕ → List β → Page α β
  | 0,xs => .tip (xs.headD fallback)
  | depth+1,xs =>
    if xs.length ≤ 1 then .tip (xs.headD fallback) else
      let left := xs.take (xs.length/2)
      let right := xs.drop (xs.length/2)
      .fork (key (left.getLastD fallback) (right.headD fallback))
        (build key fallback depth left) (build key fallback depth right)

theorem build_height (key : β → β → α) (b : β) (h : ℕ) (xs : List β) :
    (build key b h xs).height ≤ h := by
  induction h generalizing xs with
  | zero => exact le_refl _
  | succ h ih =>
    rw [build]; split
    · exact Nat.zero_le _
    · simp only [height]
      have hl := ih (xs.take (xs.length/2))
      have hr := ih (xs.drop (xs.length/2))
      omega

theorem build_entries (key : β → β → α) (b : β) (h : ℕ) (xs : List β)
    (pos : 0 < xs.length) (fit : xs.length ≤ 2^h) :
    (build key b h xs).entries = xs := by
  induction h generalizing xs with
  | zero =>
    simp only [pow_zero] at fit
    obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp (show xs.length = 1 by omega)
    simp [ha,build,entries]
  | succ h ih =>
    have cap : xs.length ≤ 2^h*2 := by simpa [pow_succ] using fit
    rw [build]; split
    next one =>
      obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp (show xs.length = 1 by omega)
      simp [ha,entries]
    next many =>
      simp only [entries]
      rw [ih _ (by simp; omega) (by simp; omega),ih _ (by simp; omega) (by simp; omega),List.take_append_drop]

def lookup [LT α] [DecidableLT α] (x : α) : Page α β → Cslib.Algorithms.Lean.TimeM ℕ β
  | .tip b => ⟨b,1⟩
  | .fork k l r => if x < k then let s := lookup x l; ⟨s.ret,s.time+1⟩
    else let s := lookup x r; ⟨s.ret,s.time+1⟩

theorem lookup_time [LT α] [DecidableLT α] (x : α) (p : Page α β) :
    (p.lookup x).time ≤ p.height+1 := by
  induction p with
  | tip => exact le_refl _
  | fork k l r il ir => simp only [lookup,height]; split <;> dsimp only <;> omega

/-- Charge cuts inside a physical page separately from secondary visits. -/
def route (child : β → Route ν) : Page ℝ β → Route ν
  | .tip b => child b
  | .fork k l r => .cut k (l.route child) (r.route child)

theorem route_depth (p : Page ℝ β) (child : β → Route ν) (n : ℕ)
    (bound : ∀ b ∈ p.entries, (child b).layout.depth ≤ n) :
    (p.route child).layout.depth ≤ p.height+n := by
  induction p with
  | tip b => simpa [entries,route,height] using bound b (by simp [entries])
  | fork k l r il ir =>
    have hl := il (fun b hb => bound b (List.mem_append_left _ hb))
    have hr := ir (fun b hb => bound b (List.mem_append_right _ hb))
    simp only [route,Route.layout,Layout.depth,height]; omega

end Page
end DCH.IntervalTree.BTree
