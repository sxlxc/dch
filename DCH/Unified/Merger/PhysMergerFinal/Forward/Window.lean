module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Lookup
public import DCH.Unified.Merger.ColumnRay.PaddedCoverage
import Mathlib.Tactic

/-! Parent fingers can enclose a larger slab than the currently active
job. The successor and predecessor enclose both smaller slabs even when
a pivot is replaced by two contacts. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Forward
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open PerturbCmp ColumnRay
open scoped Classical

variable {d : Span} {τ : Params} {vs : List Loc} {z : Point} {a b : ℝ}
  {v : ColumnRay.Window} {k : ℕ}

def Span.Holds (d : Span) (τ : Params) (vs : List Loc) (a b : ℝ) : Prop :=
  (∃ l, vs[d.lo]? = some l ∧ (l.eval τ).1 ≤ a) ∧
    (∃ r, vs[d.hi]? = some r ∧ b ≤ (r.eval τ).1)

theorem Span.Holds.upper (h : d.Holds τ vs a b) : d.hi < vs.length := by
  obtain ⟨_,eq,_⟩ := h.2
  exact (List.getElem?_eq_some_iff.mp eq).choose

def Divides (d : Span) (τ : Params) (vs : List Loc) (a b : ℝ) (z : Point) (k : ℕ) :=
  d.lo < k ∧ k ≤ d.hi ∧
    ∀ c e : ℝ, c ≤ z.1 → z.1 ≤ e → (d.left k).Holds τ vs a c ∧ (d.right k).Holds τ vs e b

theorem Span.Holds.divide (h : d.Holds τ v.all a b)
    (br : Exact.Bracket τ v z) (left : a < z.1) (right : z.1 < b) :
    Divides d τ v.all a b z v.left.length := by
  have next : v.all[v.left.length]? = some v.r := by simp [Window.all,Window.right]
  have prev : v.all[v.left.length - 1]? = some v.l := by
    simp [Window.all,Window.left,Window.right]
  obtain ⟨⟨l,hl,lo⟩,r,hr,hi⟩ := h
  have order {i j : ℕ} {u w : Loc} (lu : v.all[i]? = some u)
      (rw' : v.all[j]? = some w) (lt : (u.eval τ).1 < (w.eval τ).1) : i < j := by
    obtain ⟨i',rfl⟩ := List.getElem?_eq_some_iff.mp lu
    obtain ⟨j',rfl⟩ := List.getElem?_eq_some_iff.mp rw'
    rcases lt_trichotomy i j with less|rfl|greater
    · exact less
    · exact (lt_irrefl _ lt).elim
    exact (lt.asymm ((List.pairwise_iff_getElem.mp br.sorted) _ _ j' i' greater)).elim
  have x := order hl next (lo.trans_lt (left.trans br.right))
  have y := order prev hr (br.left.trans_lt (right.trans_le hi))
  refine ⟨x,by omega,?_⟩
  intro c e cl er
  exact ⟨⟨⟨_,hl,lo⟩,_,next,cl.trans br.right.le⟩,⟨⟨_,prev,br.left.trans er⟩,_,hr,hi⟩⟩

theorem Span.Holds.window (h : d.Holds τ vs a b)
    (ord : vs.Pairwise (fun u v => (u.eval τ).1 < (v.eval τ).1))
    (left : a < z.1) (right : z.1 < b) :
    ∃ v : ColumnRay.Window, v.all = vs ∧ Exact.Bracket τ v z ∧ Divides d τ vs a b z v.left.length := by
  obtain ⟨⟨l,hl,lo⟩,r,hr,hi⟩ := h
  obtain ⟨v,rfl,br⟩ := Exact.bracket_exists ord (z:=z)
    ⟨⟨l,List.mem_of_getElem? hl,lo.trans left.le⟩,r,List.mem_of_getElem? hr,right.trans_le hi⟩
  exact ⟨v,rfl,br,Span.Holds.divide ⟨⟨l,hl,lo⟩,r,hr,hi⟩ br left right⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Forward
