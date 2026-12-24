module

public import DCH.Parametric.TaggedKernel

/-! Complete the two arbitrary-time rounds and apply their resulting
heap to the original public hull interface. The remaining input is the
two-source merger, with its reported locator and cost contracts. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric
open Kinetic IntervalTree Primal Cslib.Algorithms.Lean
open scoped Classical
variable {σ : Type} {ops : Merger.Operations σ} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ}

/-- Theorem 8 for a secondary supporting only vertical minimum queries. -/
def bootstrap (hs : Merger.Spec ops rep φ C) {H E} (source : VerticalHeap H E) (mon : Monotone E) :
    Σ H' : Type,VerticalHeap H' (boost E) :=
  let K := Outer.Catalog.Tagged.updates hs source mon
  let search {j : ℕ} (s : Outer.Catalog.Tagged hs source j) (x : ℝ) :=
    s.data.idx.tree.root.descend (fun u => source.vertical (s.data.idx.db.heaps u).heap x) (IntervalTree.lower x) x
  ⟨K.Store,K.compile mon search (fun s x big => by
    obtain ⟨ans,tm⟩ := (s.data.queries big).vertical x
    exact ⟨ans,tm.trans ((Nat.mul_assoc ..).symm.le.trans (Nat.mul_le_mul (Outer.Catalog.Tagged.query_factor ..) (Nat.le_succ _)))⟩)⟩

/-- Preserve directional ties and arbitrary-line first-contact queries
when the secondary also supports these queries. -/
def directionalBootstrap (hs : Merger.Spec ops rep φ C) {H E} (source : Heap H E) (dir : Stores.Directional source)
    (mon : Monotone E) : Σ H' : Type,{ h : Heap H' (boost E) // Stores.Directional h } :=
  makeRound source dir mon (fun h d m => ⟨_,Outer.Catalog.Tagged.kernel hs h d m⟩)

/-- Twice apply the proved transformation, starting with the concrete
insertion-only upper chain with rebuild-on-delete. -/
def optimalHeap (hs : Merger.Spec ops rep φ C) : Σ H : Type,{ h : Heap H logBudget // Stores.Directional h } :=
  twoRounds (fun h d m => ⟨_,Outer.Catalog.Tagged.kernel hs h d m⟩)

namespace OptimalHull
variable (hs : Merger.Spec ops rep φ C)
abbrev heap := (optimalHeap hs).2.1

theorem operation {s S} (v : Stores.Valid (heap hs) s S) (op : HullOp) (legal : op.legal S) :
    let h := heap hs
    let z := Stores.call h s op
    Stores.Valid h z.ret.1 (op.apply S) ∧ ValidAnswer S op z.ret.2 ∧
      z.time+Stores.credit h z.ret.1≤Stores.credit h s+4*Stores.factor h*logBudget S.card ∧
      (HullProgram.IsQuery op → z.time≤Stores.factor h*logBudget S.card) := by
  let h := heap hs
  have ⟨out,ans,paid,worst⟩ := Stores.call_correct h (optimalHeap hs).2.2 Rebuild.logBudget_mono v op legal
  have twice := Rebuild.logBudget_twice (n:=S.card) (m:=2*S.card) (by omega)
  have pos : 1≤logBudget S.card := Nat.le_add_right 1 _
  have k : Stores.budget logBudget S.card op≤4*logBudget S.card := by
    cases op <;> simp only [Stores.budget] <;> omega
  exact ⟨out,ans,paid.trans (Nat.add_le_add_left ((Nat.mul_le_mul_left _ k).trans_eq (by ring)) _),worst⟩

theorem trace {u calls states} (r : CostedTrace (Stores.transitions (heap hs)) (Stores.initial (heap hs)) calls u states) :
    traceTime calls≤4*Stores.factor (heap hs)*traceBudget (fun s _ => logBudget s.inputs.card) states calls :=
  Stores.optimal_trace _ (optimalHeap hs).2.2 r

theorem storage {s S} (v : Stores.Valid (heap hs) s S) :
    Stores.space (heap hs) s≤(16*(heap hs).factor+32)*(S.card+1) := Stores.space_bound _ v

theorem total (s : Stores.Configuration (heap hs)) (op : HullOp) (legal : op.legal s.inputs) :
    ∃ u,(Stores.transitions (heap hs)).Tr s (op,(Stores.call (heap hs) s.state op).time) u :=
  Stores.total_calls _ (optimalHeap hs).2.2 Rebuild.logBudget_mono s op legal

end OptimalHull
end DCH.Parametric
