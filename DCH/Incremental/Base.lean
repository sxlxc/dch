module

public import DCH.Incremental.Contact
import Mathlib.Tactic

/-! A dynamic secondary heap for vertical and arbitrary-line searches.
Its base implementation deletes by rebuilding the insertion-only tree
from the remaining input list. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric
open Cslib.Algorithms.Lean IntervalTree Rebuild Kinetic

/-- The historical size increases on each insertion. Queries return a
line identity in worst-case logarithmic time, without changing the store. -/
structure VerticalHeap (H : Type) (D : ℕ → ℕ) where
  rep : H → Finset Point → ℕ → Prop
  empty : H
  insert : H → Point → TimeM ℕ H
  delete : H → Point → TimeM ℕ H
  vertical : H → ℝ → TimeM ℕ (Option Point)
  potential : H → ℕ
  space : H → ℕ
  factor : ℕ
  empty_rep : rep empty ∅ 0
  empty_credit : potential empty = 0
  space_bound : ∀ {h S n}, rep h S n → space h ≤ factor*(1+n)
  insert_ok : ∀ {h S n}, rep h S n → ∀ a ∉ S,
    let next := insert h a
    rep next.ret (Insert.insert a S) (n+1) ∧
      next.time + potential next.ret ≤ potential h + factor*logBudget (n+1)
  delete_ok : ∀ {h S n}, rep h S n → ∀ a ∈ S,
    let next := delete h a
    rep next.ret (S.erase a) n ∧
      next.time + potential next.ret ≤ potential h + factor*(D n+1)
  vertical_ok : ∀ {h S n}, rep h S n → ∀ t,
    VerticalAnswer S t (vertical h t).ret ∧ (vertical h t).time ≤ factor*logBudget n

/-- The additional query required for the arbitrary-line variant in §3.7. -/
structure Heap (H : Type) (D : ℕ → ℕ) extends VerticalHeap H D where
  contact : H → Point → TimeM ℕ (Option Point)
  contact_ok : ∀ {h S n}, rep h S n → ∀ q,
    ((Envelope.activity S q).Nonempty → BoundAnswer S q (contact h q).ret) ∧
    (contact h q).time ≤ factor*logBudget n

instance : CoeOut (Heap H D) (VerticalHeap H D) := ⟨Heap.toVerticalHeap⟩

abbrev Base := BaseStore DCH.Incremental.Tree

def baseVertical (h : Base) (t : ℝ) : TimeM ℕ (Option Point) :=
  let z := DCH.Incremental.seek h.chain t
  ⟨z.ret.map Prod.fst,z.time+1⟩

/-- Concrete functional base for Theorem 8. The same stores permit a
right-contact search for arbitrary query lines, as used in §3.7. -/
def baseHeap : Heap Base (fun n => n*logBudget n) where
  rep h S n := BaseStore.Rep DCH.Incremental.upperChain h S none n
  empty := BaseStore.empty DCH.Incremental.upperChain none
  insert := BaseStore.add DCH.Incremental.upperChain
  delete := BaseStore.erase DCH.Incremental.upperChain
  vertical := baseVertical
  contact h q := DCH.Incremental.contact h.chain q
  potential := BaseStore.credit DCH.Incremental.upperChain
  space := DCH.Incremental.upperChain.baseHeap.space
  factor := 24*(1100+1)
  empty_rep := (BaseStore.empty_valid DCH.Incremental.upperChain none).1
  empty_credit := (BaseStore.empty_valid DCH.Incremental.upperChain none).2
  space_bound := by
    intro h S n rep
    rw [Nat.add_comm 1 n]
    exact DCH.Incremental.upperChain.baseHeap.space_bound (t := none) rep
  insert_ok := BaseStore.add_ok _
  delete_ok := BaseStore.erase_ok _
  vertical_ok := by
    intro h S n rep t
    obtain ⟨ok,bound⟩ := DCH.Incremental.seek_correct rep.2.2.2.2.1 t
    have rate := logBudget_mono rep.2.2.2.1
    have pos : 1 ≤ logBudget n := Nat.le_add_right 1 _
    refine ⟨?_,show (DCH.Incremental.seek h.chain t).time+1 ≤ _ by omega⟩
    cases e : (DCH.Incremental.seek h.chain t).ret with
    | none => simpa [baseVertical,e,VerticalAnswer] using ok.vacant.mp e
    | some a =>
      obtain ⟨z,rfl⟩ := ok.answer _ e
      simpa [baseVertical,e,VerticalAnswer,Kinetic.Tournament.record] using And.intro z.stored z.active
  contact_ok := by
    intro h S n rep q
    have rate := logBudget_mono rep.2.2.2.1
    have pos : 1 ≤ logBudget n := Nat.le_add_right 1 _
    have cost := DCH.Incremental.contact_cost rep.2.2.2.2.1 q
    exact ⟨DCH.Incremental.contact_ok rep.2.2.2.2.1 q,by omega⟩

end DCH.Parametric
