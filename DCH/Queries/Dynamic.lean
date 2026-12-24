module

public import DCH.Queries.Stores
public import DCH.Hull
import Mathlib.Tactic

/-! Functional dynamic hull with all public operations of §2.1. The
parametric heap is shared only through its verified operation contracts.
Instantiating the insertion-only base gives a complete rebuilding baseline.
An optimal parametric heap gives logarithmic bounds for all operations. -/

@[expose] public section
noncomputable section
namespace DCH.Primal
open IntervalTree Parametric Cslib.Algorithms.Lean Rebuild

namespace Stores
variable {H : Type} {D : ℕ → ℕ}

def call (hp : Heap H D) (s : Stores H) : HullOp → TimeM ℕ (Stores H × Answer)
  | .insert p => do return (← addPoint hp s p,.done)
  | .delete p => do return (← erasePoint hp s p,.done)
  | .extreme d => do return (s,← extreme (queries hp s) d)
  | .tangent q | .neighbor q => do return (s,← tangent (queries hp s) s.size q)

def budget (D : ℕ → ℕ) (n : ℕ) : HullOp → ℕ
  | .delete _ => logBudget n+D (2*n)+1
  | _ => logBudget n

def factor (hp : Heap H D) := 1024*(hp.factor+1)

theorem call_correct (hp : Heap H D) (dir : Directional hp) (mono : Monotone D)
    {s : Stores H} {S : Finset Point} (v : Valid hp s S) (op : HullOp) (legal : op.legal S) :
    let z := call hp s op
    Valid hp z.ret.1 (op.apply S) ∧ ValidAnswer S op z.ret.2 ∧
    z.time+credit hp z.ret.1 ≤ credit hp s+factor hp*budget D S.card op ∧
    (HullProgram.IsQuery op → z.time ≤ factor hp*logBudget S.card) := by
  have sv := queries_valid dir v
  have b := queries_bound v
  have liveSize : s.size = S.card := live v .east false
  have pos : 1 ≤ logBudget S.card := Nat.le_add_right 1 _
  have qCost {time : ℕ} (h : time ≤ 25*(hp.factor*(logBudget S.card+1))+84) :
      time ≤ factor hp*logBudget S.card := by
    unfold factor
    nlinarith [Nat.mul_le_mul_left hp.factor pos]
  cases op with
  | insert p =>
    obtain ⟨rep,work⟩ := add_ok hp v legal
    have logLe : logBudget (S.card+1) ≤ 2*logBudget S.card := by
      have := logBudget_twice (n := S.card) (m := S.card+1) (by omega)
      omega
    refine ⟨rep,trivial,work.trans (Nat.add_le_add_left ?_ _),False.elim⟩
    change 8*(6*hp.factor+25)*logBudget (S.card+1) ≤ factor hp*logBudget S.card
    calc
      _ ≤ 8*(6*hp.factor+25)*(2*logBudget S.card) := Nat.mul_le_mul_left _ logLe
      _ ≤ _ := by unfold factor; nlinarith
  | delete p =>
    obtain ⟨rep,work⟩ := erase_ok hp mono v legal
    refine ⟨rep,trivial,work.trans (Nat.add_le_add_left ?_ _),False.elim⟩
    dsimp [budget,factor]
    nlinarith
  | extreme d =>
    have work := qCost (Nat.le_trans (extreme_cost b d) (by omega))
    refine ⟨v,extreme_correct_all sv d,?_,fun _ => work⟩
    change (extreme _ d).time + credit hp s ≤ credit hp s + factor hp*logBudget S.card
    omega
  | tangent q =>
    have work := qCost (tangent_cost b S.card q)
    change Valid hp s S ∧ ValidAnswer S (.tangent q) (tangent _ s.size q).ret ∧ _
    simp only [liveSize]
    refine ⟨v,tangent_correct sv q,?_,?_⟩
    · change (tangent _ s.size q).time+credit hp s ≤ credit hp s+factor hp*logBudget S.card
      rw [liveSize]; omega
    · intro _; change (tangent _ s.size q).time ≤ _; rwa [liveSize]
  | neighbor q =>
    have work := qCost (tangent_cost b S.card q)
    refine ⟨v,?_,?_,?_⟩
    · change ValidAnswer S (.neighbor q) (tangent _ s.size q).ret
      rw [liveSize]
      exact neighbor_correct sv legal
    · change (tangent _ s.size q).time+credit hp s ≤ credit hp s+factor hp*logBudget S.card
      rw [liveSize]; omega
    · intro _; change (tangent _ s.size q).time ≤ _; rwa [liveSize]

/-- The actual costed transitions. Query tasks are read-only. -/
structure Configuration (hp : Heap H D) where
  state : Stores H
  inputs : Finset Point
  valid : Valid hp state inputs

def initial (hp : Heap H D) : Configuration hp := ⟨empty hp,∅,empty_valid hp⟩

def transitions (hp : Heap H D) : Cslib.LTS (Configuration hp) (HullOp × ℕ) where
  Tr s label u := label.1.legal s.inputs ∧
    u.state = (call hp s.state label.1).ret.1 ∧ u.inputs = label.1.apply s.inputs ∧
    label.2 = (call hp s.state label.1).time

theorem total_calls (hp : Heap H D) (dir : Directional hp) (mono : Monotone D)
    (s : Configuration hp) (op : HullOp) (h : op.legal s.inputs) :
    ∃ u, (transitions hp).Tr s (op,(call hp s.state op).time) u := by
  let v := (call_correct hp dir mono s.valid op h).1
  exact ⟨⟨_,_,v⟩,h,rfl,rfl,rfl⟩

theorem trace_cost (hp : Heap H D) (dir : Directional hp) (mono : Monotone D)
    {v ops states} (tr : CostedTrace (transitions hp) (initial hp) ops v states) :
    traceTime ops ≤ factor hp * traceBudget (fun s op => budget D s.inputs.card op) states ops := by
  have le := potential_trace (Φ := fun s : Configuration hp => credit hp s.state)
    (budget := fun s op => budget D s.inputs.card op) (C := factor hp) (fun s op n t step => by
      obtain ⟨legal,hst,_,ht⟩ := step
      change n = (call hp s.state op).time at ht
      rw [hst,ht]
      exact (call_correct hp dir mono s.valid op legal).2.2.1) tr
  change _ + _ ≤ credit hp (empty hp) + _ at le
  rw [empty_credit] at le
  omega

theorem optimal_trace (hp : Heap H logBudget) (dir : Directional hp)
    {u ops states} (tr : CostedTrace (transitions hp) (initial hp) ops u states) :
    traceTime ops ≤ (4*factor hp)*traceBudget (fun s _ => logBudget s.inputs.card) states ops := by
  have all (s : Configuration hp) (op : HullOp) : budget logBudget s.inputs.card op ≤ 4*logBudget s.inputs.card := by
    have twice := logBudget_twice (n := s.inputs.card) (m := 2*s.inputs.card) (by omega)
    have pos : 1 ≤ logBudget s.inputs.card := Nat.le_add_right 1 _
    cases op <;> simp only [budget] <;> omega
  have le := potential_trace (Φ := fun s : Configuration hp => credit hp s.state)
    (budget := fun s _ => logBudget s.inputs.card) (C := 4*factor hp) (fun s op n t step => by
      obtain ⟨legal,hst,_,ht⟩ := step
      change n = (call hp s.state op).time at ht
      rw [hst,ht]
      have h := (call_correct hp dir logBudget_mono s.valid op legal).2.2.1
      have mult := Nat.mul_le_mul_left (factor hp) (all s op)
      rw [show factor hp*(4*logBudget s.inputs.card) = 4*factor hp*logBudget s.inputs.card by ring] at mult
      change (call hp s.state op).time+credit hp (call hp s.state op).ret.1 ≤ credit hp s.state + _
      omega) tr
  change _ + _ ≤ credit hp (empty hp) + _ at le
  rw [empty_credit] at le
  omega

/-- All operations of the public interface with an explicit implementation.
For deletion this instance rebuilds and has a linear-logarithmic budget. -/
theorem base_dynamic {s S} (v : Valid baseHeap s S) (op : HullOp) (legal : op.legal S) :
    let z := call baseHeap s op
    Valid baseHeap z.ret.1 (op.apply S) ∧ ValidAnswer S op z.ret.2 ∧
    z.time+credit baseHeap z.ret.1 ≤ credit baseHeap s+factor baseHeap*budget (fun n => n*logBudget n) S.card op ∧
    (HullProgram.IsQuery op → z.time ≤ factor baseHeap*logBudget S.card) :=
  call_correct baseHeap baseVertical_directional (fun _ _ le => Nat.mul_le_mul le (logBudget_mono le)) v op legal

end Stores
end DCH.Primal
