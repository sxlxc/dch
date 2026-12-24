module

public import DCH.Columns.Dictionary
import Mathlib.Tactic

/-! The column update returns the two old endpoints and the two new ones.
The proof connects its red-black searches to the geometric reduction. -/

@[expose] public section
noncomputable section
namespace DCH.Columns.Dictionary
open RBTree RBNode

def score (high : Bool) (p : Point) := if high then p.2 else -p.2

def lookup (high : Bool) (x : ℝ) (t : Store) : Option Point × ℕ :=
  let (p,n) := endpoint high x t
  (p.map ofLex,n)

theorem lookup_iff (high : Bool) (t : Store) (wf : t.WF compare) (x : ℝ) (p : Point) :
    p ∈ (lookup high x t).1 ↔ p ∈ representatives (score high) (contents t) ∧ p.1 = x := by
  let res := (endpoint high x t).1
  obtain ⟨found,best⟩ := endpoint_correct high x t wf.out.1
  have hm : p ∈ (lookup high x t).1 ↔ toLex p ∈ res := by
    simp [lookup,res]
  rw [hm,mem_representatives,mem_contents]
  have cmp (a b : Key) (eq : (ofLex a).1 = (ofLex b).1)
      (h : if high then a ≤ b else b ≤ a) : score high (ofLex a) ≤ score high (ofLex b) := by
    cases high <;> simp_all [score,Prod.Lex.le_iff]
  constructor
  · intro h
    obtain ⟨mem,hx⟩ := found _ h
    refine ⟨⟨mem,?_⟩,hx⟩
    intro q hq he
    obtain ⟨z,hz,hcmp⟩ := best (toLex q) (mem_contents.mp hq) (he.trans hx)
    have heq := Option.some.inj ((Option.mem_def.mp hz).symm.trans (Option.mem_def.mp h))
    rw [heq] at hcmp
    exact cmp (toLex q) (toLex p) he hcmp
  rintro ⟨⟨hp,hmax⟩,hx⟩
  obtain ⟨z,hz,hcmp⟩ := best (toLex p) hp hx
  obtain ⟨hzmem,hzx⟩ := found _ hz
  have same : p.1 = (ofLex z).1 := hx.trans hzx.symm
  have hi := cmp (toLex p) z same hcmp
  change score high p ≤ score high (ofLex z) at hi
  have lo := hmax (ofLex z) (mem_contents.mpr hzmem) same.symm
  have eq : p.2 = (ofLex z).2 := by cases high <;> simpa [score] using le_antisymm hi lo
  exact show toLex p ∈ res from (show z = toLex p from (Prod.ext same eq).symm) ▸ hz

inductive Edit
  | add | remove

def Edit.apply (e : Edit) (p : Point) (S : Finset Point) :=
  match e with
  | .add => insert p S
  | .remove => S.erase p

structure Change where
  store : Store
  oldTop : Option Point
  newTop : Option Point
  oldBottom : Option Point
  newBottom : Option Point
  visits : ℕ

def change (e : Edit) (p : Point) (t : Store) : Change :=
  let (a,i) := lookup true p.1 t
  let (b,j) := lookup false p.1 t
  let (u,n) := match e with
    | .add => Tree.insert compare (toLex p) t
    | .remove => Tree.erase (compare (toLex p)) t
  let (c,k) := lookup true p.1 u
  let (d,l) := lookup false p.1 u
  ⟨u,a,c,b,d,i+j+n+k+l⟩

private theorem replace_column {t u : Store} (wf : t.WF compare) (wu : u.WF compare)
    (high : Bool) (x : ℝ) (off : ∀ p : Point, p.1 ≠ x → (p ∈ contents t ↔ p ∈ contents u)) :
    (representatives (score high) (contents t) \ (lookup high x t).1.toFinset) ∪
      (lookup high x u).1.toFinset = representatives (score high) (contents u) := by
  ext p
  simp only [Finset.mem_union,Finset.mem_sdiff,Option.mem_toFinset,lookup_iff high t wf,
    lookup_iff high u wu]
  by_cases h : p.1 = x
  · tauto
  · have eq := unchanged_off_column off (score high) h
    tauto

private theorem log_mono {a b : ℕ} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  exact (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le (by omega : a ≠ 0)).trans h)

theorem change_ok (e : Edit) (p : Point) (t : Store) (wf : t.WF compare) :
    let c := change e p t
    c.store.WF compare ∧ contents c.store = e.apply p (contents t) ∧
    (tops (contents t) \ c.oldTop.toFinset) ∪ c.newTop.toFinset = tops (contents c.store) ∧
    (bottoms (contents t) \ c.oldBottom.toFinset) ∪ c.newBottom.toFinset = bottoms (contents c.store) ∧
    c.visits ≤ 12*((contents t).card+1).log2+10 := by
  let op := match e with
    | .add => Tree.insert compare (toLex p) t
    | .remove => Tree.erase (compare (toLex p)) t
  have hs : op.1.WF compare ∧ contents op.1 = e.apply p (contents t) ∧
      op.2 ≤ 4*((contents t).card+1).log2+2 := by
    cases e with
    | add =>
      obtain ⟨w,m,h⟩ := insert_correct t wf p
      exact ⟨w,m,h.trans (by omega)⟩
    | remove => exact erase_correct t wf p
  obtain ⟨wu,mu,nu⟩ := hs
  have off (q : Point) (h : q.1 ≠ p.1) : q ∈ contents t ↔ q ∈ contents op.1 := by
    have hne : q ≠ p := fun he => h (congrArg Prod.fst he)
    rw [mu]; cases e <;> simp [Edit.apply,hne]
  have growth : (contents op.1).card ≤ (contents t).card+1 := by
    rw [mu]; cases e with
    | add => exact Finset.card_insert_le ..
    | remove => exact Finset.card_erase_le.trans (Nat.le_succ _)
  have hd := wf.depth_bound
  have hu := wu.depth_bound
  rw [size_eq_card _ wf] at hd
  rw [size_eq_card _ wu] at hu
  have lg := log_mono (show (contents op.1).card+1 ≤ 2*((contents t).card+1) by omega)
  rw [Nat.log2_two_mul (by omega)] at lg
  have i := endpoint_cost true p.1 t
  have j := endpoint_cost false p.1 t
  have k := endpoint_cost true p.1 op.1
  have l := endpoint_cost false p.1 op.1
  exact ⟨wu,mu,replace_column wf wu true p.1 off,replace_column wf wu false p.1 off,
    show (endpoint true p.1 t).2+(endpoint false p.1 t).2+op.2+
      (endpoint true p.1 op.1).2+(endpoint false p.1 op.1).2 ≤ _ by omega⟩

end DCH.Columns.Dictionary
