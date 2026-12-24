module

public import DCH.IntervalTree.Capacity
import Mathlib.Tactic

/-! Lowest-common-ancestor searches in the actual B-tree. Chunk keys
already present in a subtree stay there; when opposite endpoints reach
different children, the local page supplies a separator strictly between
them. This exposes the chargeable leaf keys of low-height nodes. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BTree

def Page.firstCut {β : Type*} (I : Range) : Page ℝ β → Option ℝ
  | .tip _ => none
  | .fork k l r =>
    if I.hi < k then l.firstCut I else if (k : EReal) < I.lo then r.firstCut I else some k

theorem Page.endpoint_in_child {g h} (p : Page ℝ (Tree ℝ g h)) (hg : 2 ≤ g)
    (ord : ∀ b ∈ p.entries, (leaves b).Pairwise (· < ·)) (divide : p.Divides low high)
    (x : ℝ) (member : x ∈ p.entries.flatMap leaves) :
    x ∈ leaves (p.lookup x).ret := by
  induction p with
  | tip b => simpa [entries,lookup] using member
  | fork k l r il ir =>
    have left (b) (hb : b ∈ l.entries) := ord b (List.mem_append_left _ hb)
    have right (b) (hb : b ∈ r.entries) := ord b (List.mem_append_right _ hb)
    obtain ⟨below,above,dl,dr⟩ := divide
    rcases List.mem_flatMap.mp member with ⟨b,hb,hx⟩
    rcases List.mem_append.mp hb with hl|hr
    · have hi := (between_ends hg _ (left b hl) _ hx).2.trans_lt (below b hl)
      exact (by simpa [lookup,hi] using il left dl (List.mem_flatMap.mpr ⟨_,hl,hx⟩))
    · have lo := (above b hr).trans_le (between_ends hg _ (right b hr) _ hx).1
      exact (by simpa [lookup,lo.not_gt] using ir right dr (List.mem_flatMap.mpr ⟨_,hr,hx⟩))

theorem Page.split_lookup {β : Type*} (p : Page ℝ β) (a b : ℝ) (lt : a < b) :
    let R : Range := ⟨a,b,(EReal.coe_le_coe_iff.mpr lt.le)⟩
    p.firstCut R = none → (p.lookup a).ret = (p.lookup b).ret := by
  dsimp only
  induction p with
  | tip => simp [lookup]
  | fork k l r il ir =>
    intro miss
    by_cases left : b < k
    · simpa [lookup,left,lt.trans left] using il (by simpa [firstCut,left] using miss)
    · by_cases right : k < a
      · simpa [lookup,right.not_gt,(right.trans lt).not_gt] using ir (by simpa [firstCut,left,right] using miss)
      · simp [firstCut,left,right] at miss

theorem Page.fresh_height {g h} (hg : 2 ≤ g) (t : Tree ℝ g h) (u : NodeName)
    (above : h < u.1) : ¬ Route.used u (subtreeRoute hg t).layout := by
  induction h with
  | zero =>
    change ¬ ((0,t) = u ∨ False)
    rintro (rfl|hf) <;> simp_all
  | succ h ih =>
    let cs := t.val
    let ne := List.ne_nil_of_length_pos (by change 0 < t.val.length; have := t.property.1; omega : 0 < cs.length)
    let p := buildPage cs ne
    have none (page : Page ℝ (Tree ℝ g h)) : ¬ Route.used u ((page.route (subtreeRoute hg)).layout) := by
      induction page with
      | tip z => exact ih z (by omega)
      | fork k l r il ir => exact fun used => used.elim il ir
    change ¬ ((h+1,low t) = u ∨ _)
    rintro (rfl|sub)
    · omega
    · exact none p sub

theorem page_home_crosses {g h} (hg : 2 ≤ g) (cs : List (Tree ℝ g h)) (ne : cs ≠ []) (u : NodeName)
    (addr : u.1 = h+1) (R : Range)
    (home : ((Layout.slot u ((buildPage cs ne).route (subtreeRoute hg)).layout).canonical R).ret = some u) :
    ∃ k ∈ ((buildPage cs ne).route (subtreeRoute hg)).keys, k ∈ R.points := by
  apply Route.canonical_crosses u _ _ _ home
  have fresh (p : Page ℝ (Tree ℝ g h)) : ¬ Route.used u (p.route (subtreeRoute hg)).layout := by
    induction p with
    | tip t => exact Page.fresh_height hg t u (by omega)
    | fork k l r il ir => exact fun used => used.elim il ir
  exact fresh _

end DCH.IntervalTree.BTree
