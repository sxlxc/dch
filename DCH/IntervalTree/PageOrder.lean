module

public import DCH.IntervalTree.Page
import Mathlib.Tactic

/-! The comparison pages over real endpoints: each cut is in the gap
between its two adjacent child spans. This proves the ordering required
by the actual vertical and two-sided query algorithms. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BTree.Page
open Set
variable {β ν : Type*}

def Divides (lo hi : β → ℝ) : Page ℝ β → Prop
  | .tip _ => True
  | .fork k l r => (∀ b ∈ l.entries, hi b < k) ∧ (∀ b ∈ r.entries, k < lo b) ∧
      l.Divides lo hi ∧ r.Divides lo hi

theorem extreme_children {lo hi : β → ℝ} {xs : List β} (ne : xs ≠ [])
    (width : ∀ b ∈ xs, lo b ≤ hi b) (ord : xs.Pairwise (fun a b => hi a < lo b)) :
    ∀ b ∈ xs, lo (xs.head ne) ≤ lo b ∧ hi b ≤ hi (xs.getLast ne) := by
  intro b hb
  constructor
  · cases xs with
    | nil => contradiction
    | cons a xs =>
      rcases List.mem_cons.mp hb with rfl|hm
      · exact le_rfl
      · exact (width a (by simp)).trans ((List.pairwise_cons.mp ord).1 b hm).le
  · have eq := List.dropLast_append_getLast ne
    have split := List.pairwise_append.mp (eq ▸ ord : (xs.dropLast ++ [xs.getLast ne]).Pairwise _)
    rcases List.mem_append.mp (show b ∈ xs.dropLast ++ [xs.getLast ne] by rw [eq]; exact hb) with hm|hm
    · exact ((split.2.2 b hm _ (by simp)).le).trans (width _ (List.getLast_mem ne))
    · rw [List.mem_singleton.mp hm]

def midpoint (lo hi : β → ℝ) (a b : β) := (hi a+lo b)/2

theorem build_divides (lo hi : β → ℝ) (b : β) (h : ℕ) (xs : List β) (pos : 0 < xs.length)
    (fit : xs.length ≤ 2^h) (width : ∀ z ∈ xs, lo z ≤ hi z)
    (ord : xs.Pairwise (fun a c => hi a < lo c)) :
    (build (midpoint lo hi) b h xs).Divides lo hi := by
  induction h generalizing xs with
  | zero => trivial
  | succ h ih =>
    rw [build]; split
    · trivial
    next big =>
      let l := xs.take (xs.length/2)
      let r := xs.drop (xs.length/2)
      have eq : l ++ r = xs := List.take_append_drop ..
      have cap : xs.length ≤ 2^h*2 := by simpa [pow_succ] using fit
      have lp : 0 < l.length := by simp [l]; omega
      have rp : 0 < r.length := by simp [r]; omega
      have lf : l.length ≤ 2^h := by simp [l]; omega
      have rf : r.length ≤ 2^h := by simp [r]; omega
      have ln : l ≠ [] := List.ne_nil_of_length_pos lp
      have rn : r ≠ [] := List.ne_nil_of_length_pos rp
      have ord' := List.pairwise_append.mp (eq ▸ ord : (l++r).Pairwise _)
      have wl : ∀ z ∈ l, lo z ≤ hi z := fun z hz => width z (eq ▸ List.mem_append_left _ hz)
      have wr : ∀ z ∈ r, lo z ≤ hi z := fun z hz => width z (eq ▸ List.mem_append_right _ hz)
      have gap := ord'.2.2 (l.getLast ln) (List.getLast_mem ln) (r.head rn) (List.head_mem rn)
      change (∀ z ∈ (build _ b h l).entries, hi z < midpoint lo hi (l.getLastD b) (r.headD b)) ∧
        (∀ z ∈ (build _ b h r).entries, midpoint lo hi (l.getLastD b) (r.headD b) < lo z) ∧ _ ∧ _
      rw [build_entries _ b h l lp lf,build_entries _ b h r rp rf]
      simp only [midpoint,List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast ln,List.headD_eq_head?_getD,
        List.head?_eq_some_head rn,Option.getD_some]
      refine ⟨?_,?_,ih l lp lf wl ord'.1,ih r rp rf wr ord'.2.1⟩
      · intro z hz; have := (extreme_children ln wl ord'.1 z hz).2; linarith
      · intro z hz; have := (extreme_children rn wr ord'.2.1 z hz).1; linarith

theorem entries_nonempty (p : Page α β) : p.entries ≠ [] := by
  induction p with
  | tip => simp [entries]
  | fork _ _ _ il _ => simp [entries,il]

theorem route_ordered (p : Page ℝ β) (lo hi : β → ℝ) (child : β → Route ν)
    (S : Finset Point) (bucket : ν → Finset Point) (split : p.Divides lo hi)
    (D : Set ℝ) (conn : D.OrdConnected) (width : ∀ z ∈ p.entries, lo z ≤ hi z)
    (ends : ∀ z ∈ p.entries, lo z ∈ D ∧ hi z ∈ D)
    (under : ∀ z ∈ p.entries, ∀ E : Set ℝ, E.OrdConnected → lo z ∈ E → hi z ∈ E →
      ((child z).layout.materialize bucket).Ordered S E) :
    ((p.route child).layout.materialize bucket).Ordered S D := by
  induction p generalizing D with
  | tip z =>
    have hz : z ∈ (Page.tip (α := ℝ) z).entries := by simp [entries]
    exact under z hz D conn (ends z hz).1 (ends z hz).2
  | fork k l r il ir =>
    obtain ⟨left,right,lv,rv⟩ := split
    have ml : ∀ z ∈ l.entries, z ∈ l.entries ++ r.entries := fun _ hz => List.mem_append_left _ hz
    have mr : ∀ z ∈ r.entries, z ∈ l.entries ++ r.entries := fun _ hz => List.mem_append_right _ hz
    have hl := List.head_mem l.entries_nonempty
    have hr := List.head_mem r.entries_nonempty
    refine ⟨conn.out (ends _ (ml _ hl)).2 (ends _ (mr _ hr)).1 ⟨(left _ hl).le,(right _ hr).le⟩,?_,?_⟩
    · apply il lv _ (conn.inter ordConnected_Iio) (fun z hz => width z (ml z hz)) _ (fun z hz => under z (ml z hz))
      intro z hz
      exact ⟨⟨(ends z (ml z hz)).1,(width z (ml z hz)).trans_lt (left z hz)⟩,⟨(ends z (ml z hz)).2,left z hz⟩⟩
    · apply ir rv _ (conn.inter ordConnected_Ici) (fun z hz => width z (mr z hz)) _ (fun z hz => under z (mr z hz))
      intro z hz
      exact ⟨⟨(ends z (mr z hz)).1,(right z hz).le⟩,⟨(ends z (mr z hz)).2,(right z hz).le.trans (width z (mr z hz))⟩⟩

end DCH.IntervalTree.BTree.Page
