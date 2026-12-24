module

public import DCH.IntervalTree.QueryHeight
import Mathlib.Tactic

/-! A routing search produces the leaf cursor for an endpoint insertion.
The sibling lists specify the path context; the underlying comparison
search reads one separator at each fork of the balanced page. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BTree
variable {β : Type*}

structure Position (β : Type*) where
  left : List β
  val : β
  right : List β

def Page.position (x : ℝ) : Page ℝ β → Position β
  | .tip b => ⟨[],b,[]⟩
  | .fork k l r =>
    if x < k then
      let p := l.position x
      {p with right := p.right ++ r.entries}
    else
      let p := r.position x
      {p with left := l.entries ++ p.left}

theorem Page.position_eq (x : ℝ) (p : Page ℝ β) :
    let s := p.position x
    s.left ++ s.val::s.right = p.entries := by
  induction p with
  | tip => rfl
  | fork k l r il ir =>
    simp only [position,entries]; split
    · simpa [List.append_assoc] using congrArg (· ++ r.entries) il
    · simpa [List.append_assoc] using congrArg (l.entries ++ ·) ir

theorem Page.position_lookup (x : ℝ) (p : Page ℝ β) : (p.position x).val = (p.lookup x).ret := by
  induction p with
  | tip => rfl
  | fork k l r il ir => simp only [position,lookup]; split <;> assumption

theorem Page.position_neighbors {lo hi : β → ℝ} (x : ℝ) (p : Page ℝ β) (valid : p.Divides lo hi) :
    (∀ b ∈ (p.position x).left, hi b < x) ∧ (∀ b ∈ (p.position x).right, x < lo b) := by
  induction p with
  | tip => simp [position]
  | fork k l r il ir =>
    obtain ⟨left,right,lv,rv⟩ := valid
    simp only [position]; split
    next hx =>
      refine ⟨(il lv).1,fun b hb => ?_⟩
      exact (List.mem_append.mp hb).elim ((il lv).2 b) (fun hr => hx.trans (right b hr))
    next hx =>
      refine ⟨fun b hb => ?_,(ir rv).2⟩
      exact (List.mem_append.mp hb).elim (fun hl => (left b hl).trans_le (le_of_not_gt hx)) ((ir rv).1 b)

def seekChild {g h} (cs : List (Tree ℝ g h)) (ne : cs ≠ []) (x : ℝ) :=
  (buildPage cs ne).position x

theorem seekChild_eq {g h} (cs : List (Tree ℝ g h)) (ne : cs ≠ []) (x : ℝ) :
    let s := seekChild cs ne x
    s.left ++ s.val :: s.right = cs := ((buildPage cs ne).position_eq x).trans (page_entries cs ne)

theorem seekChild_degree {g h} (cs : List (Tree ℝ g h)) (ne : cs ≠ []) (x : ℝ) :
    let s := seekChild cs ne x
    s.left.length+1+s.right.length = cs.length := by
  simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using congrArg List.length (seekChild_eq cs ne x)

theorem seekChild_neighbors {g h} (hg : 2 ≤ g) (cs : List (Tree ℝ g h)) (ne : cs ≠ []) (x : ℝ)
    (ord : (cs.flatMap leaves).Pairwise (· < ·)) :
    let s := seekChild cs ne x
    (∀ z ∈ s.left.flatMap leaves, z < x) ∧ (∀ z ∈ s.right.flatMap leaves, x < z) := by
  let s := seekChild cs ne x
  have ends := Page.position_neighbors x _ (page_divides hg cs ne ord)
  change (∀ t ∈ s.left, high t < x) ∧ (∀ t ∈ s.right, x < low t) at ends
  have inCS : ∀ c ∈ s.left ++ s.val::s.right, c ∈ cs := fun c hc => seekChild_eq cs ne x ▸ hc
  change (∀ z ∈ s.left.flatMap leaves, z < x) ∧ (∀ z ∈ s.right.flatMap leaves, x < z)
  constructor
  · intro z hz
    obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp hz
    exact (between_ends hg c ((List.pairwise_flatMap.mp ord).1 _ (inCS _ (by simp [hc]))) z hm).2.trans_lt (ends.1 c hc)
  · intro z hz
    obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp hz
    exact (ends.2 c hc).trans_le (between_ends hg c ((List.pairwise_flatMap.mp ord).1 _ (inCS _ (by simp [hc]))) z hm).1

structure LeafSite (g : ℕ) where
  path : Path ℝ g 0
  key : ℝ

def descend {g} (hg : 2 ≤ g) (x : ℝ) : {h : ℕ} → (t : Tree ℝ g h) → Path ℝ g h → LeafSite g
  | 0,k,p => ⟨p,k⟩
  | _+1,t,p =>
    let nonempty : t.val ≠ [] := List.ne_nil_of_length_pos (by have := t.property.1; omega)
    let s := seekChild t.val nonempty x
    let deg := seekChild_degree t.val nonempty x
    descend hg x s.val (.up s.left s.right (by rw [deg]; exact t.property) p)

theorem descend_closes {g} (hg : 2 ≤ g) (x : ℝ) {h} (t : Tree ℝ g h) (p : Path ℝ g h) :
    let v := descend hg x t p
    v.path.close v.key = p.close t := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [descend]
    dsimp only
    rw [ih,Path.close]
    congr 1
    exact Subtype.ext (seekChild_eq _ _ _)

end DCH.IntervalTree.BTree
