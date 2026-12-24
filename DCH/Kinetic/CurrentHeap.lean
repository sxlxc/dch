module

public import DCH.Kinetic.TwoRounds
import all Batteries.Recycling.RBTree.Basic

/-! Convert historical space to live-size space by rebuilding the actual
heap when half of the historical inputs have been deleted. An auxiliary
red-black dictionary holds precisely the live lines for enumeration.
All rebuilding is on the triggering deletion and preserves current time. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic

open Cslib.Algorithms.Lean Rebuild Columns Dictionary

structure CurrentHeap (H : Type) where
  heap : H
  keys : Dictionary.Store
  sizes : Rebuild.Epoch
  time : Option ℝ

def CurrentHeap.Rep {H} (A : Instance H logBudget) (s : CurrentHeap H) (S : Finset Point) (t : Option ℝ) :=
  s.keys.WF compare ∧ Dictionary.contents s.keys = S ∧ s.sizes.live = S.card ∧
    s.time = t ∧ A.rep s.heap S t s.sizes.history

def CurrentHeap.credit {H} (A : Instance H logBudget) (s : CurrentHeap H) :=
  A.potential s.heap + 12*(A.factor+1)*s.sizes.potential

def CurrentHeap.space {H} (A : Instance H logBudget) (s : CurrentHeap H) :=
  A.space s.heap + s.keys.size + 4

def CurrentHeap.empty {H} (A : Instance H logBudget) (t : Option ℝ) : CurrentHeap H :=
  ⟨A.empty t,.nil,⟨0,0,le_rfl,le_rfl⟩,t⟩

theorem CurrentHeap.empty_ok {H} (A : Instance H logBudget) (t : Option ℝ) :
    (empty A t).Rep A ∅ t ∧ (empty A t).credit A = 0 :=
  ⟨⟨.mk trivial .nil,rfl,rfl,rfl,A.empty_rep t⟩,by simp [empty,credit,Epoch.potential,A.empty_credit]⟩

theorem CurrentHeap.space_ok {H} (A : Instance H logBudget) {s S t} (ok : CurrentHeap.Rep A s S t) :
    s.space A ≤ 8*(A.factor+1)*(S.card+1) := by
  obtain ⟨wf,set,size,_,heap⟩ := ok
  have used := A.space_bound heap
  have den := s.sizes.density
  rw [size] at den
  have cap := Nat.mul_le_mul_left A.factor (Nat.add_le_add_right den 1)
  unfold space
  rw [size_eq_card _ wf,set]; nlinarith

def CurrentHeap.insert {H} (A : Instance H logBudget) (s : CurrentHeap H) (p : Point) : TimeM ℕ (CurrentHeap H) :=
  let keys := Tree.insert compare (toLex p) s.keys
  let z := A.insert s.heap p
  ⟨⟨z.ret,keys.1,s.sizes.insert,s.time⟩,z.time+keys.2+2⟩

theorem CurrentHeap.insert_ok {H} (A : Instance H logBudget) {s S t} (ok : CurrentHeap.Rep A s S t)
    {p : Point} (fresh : p ∉ S) :
    let z := s.insert A p
    z.ret.Rep A (Insert.insert p S) t ∧ z.time+z.ret.credit A ≤ s.credit A + 64*(A.factor+1)*logBudget S.card := by
  obtain ⟨wf,set,sz,clock,heap⟩ := ok
  obtain ⟨kwf,ks,kcost⟩ := Dictionary.insert_correct s.keys wf p
  obtain ⟨v,cost⟩ := A.insert_ok heap p fresh
  have card := Finset.card_insert_of_notMem fresh
  rw [set] at ks kcost
  refine ⟨⟨kwf,ks,by change s.sizes.live+1 = _; rw [sz,card],clock,v⟩,?_⟩
  have dens := s.sizes.density
  have bound := logBudget_twice (n := S.card) (m := s.sizes.history+1) (by omega)
  have grow := Nat.mul_le_mul_left A.factor bound
  have reserve := Nat.mul_le_mul_left (12*(A.factor+1)) (insert_credit s.sizes)
  rw [sz] at reserve
  have lg := Nat.log_le_clog 2 (S.card+1)
  rw [Nat.log2_eq_log_two] at kcost
  have scale : 1 ≤ logBudget S.card := Nat.le_add_right ..
  have f := Nat.mul_le_mul_left A.factor scale
  change (A.insert s.heap p).time+(Tree.insert compare (toLex p) s.keys).2+2+
    (A.potential (A.insert s.heap p).ret+12*(A.factor+1)*s.sizes.insert.potential) ≤
    A.potential s.heap+12*(A.factor+1)*s.sizes.potential+64*(A.factor+1)*logBudget S.card
  change (Tree.insert compare (toLex p) s.keys).2 ≤ 2*Nat.log 2 (S.card+1)+2 at kcost
  have dc : Nat.clog 2 (S.card+1) ≤ logBudget S.card := Nat.le_add_left ..
  nlinarith

def CurrentHeap.query {H} (A : Instance H logBudget) (s : CurrentHeap H) (u : ℝ) :
    TimeM ℕ (CurrentHeap H × Option Point) :=
  let z := A.query s.heap u
  ⟨(⟨z.ret.1,s.keys,s.sizes,some u⟩,z.ret.2),z.time+1⟩

theorem CurrentHeap.query_ok {H} (A : Instance H logBudget) {s S t} (ok : CurrentHeap.Rep A s S t)
    (u : ℝ) (later : MonotoneTime t u) :
    let z := s.query A u
    z.ret.1.Rep A S (some u) ∧ Minimum S u z.ret.2 ∧ z.time + z.ret.1.credit A ≤ s.credit A + A.factor+1 := by
  obtain ⟨wf,set,size,_,heap⟩ := ok
  obtain ⟨state,minim,cost⟩ := A.query_ok heap u later
  exact ⟨⟨wf,set,size,rfl,state⟩,minim,by dsimp only [query,credit]; omega⟩

/-- Scan in ascending order with one visit per dictionary record. -/
def survivors (t : Dictionary.Store) := t.toList.map ofLex

theorem survivors_ok (t : Dictionary.Store) (wf : t.WF compare) :
    (survivors t).Nodup ∧ (survivors t).toFinset = Dictionary.contents t ∧ (survivors t).length = t.size := by
  have nd : t.toList.Nodup := wf.out.1.toList_sorted.imp (fun {a b} h => (compare_lt_iff_lt.mp h.1).ne)
  exact ⟨nd.map ofLex.injective,by ext p; simp [survivors,Dictionary.contents],by simp [survivors,RBTree.RBNode.size_eq]⟩

def CurrentHeap.erase {H} (A : Instance H logBudget) (s : CurrentHeap H) (p : Point) : TimeM ℕ (CurrentHeap H) :=
  let keys := Tree.erase (compare (toLex p)) s.keys
  if s.sizes.rebuildDue then
    let z := A.load (A.empty s.time) (survivors keys.1)
    ⟨⟨z.ret,keys.1,s.sizes.delete,s.time⟩,keys.2+z.time+keys.1.size+A.space s.heap+3⟩
  else
    let z := A.delete s.heap p
    ⟨⟨z.ret,keys.1,s.sizes.delete,s.time⟩,keys.2+z.time+2⟩

end DCH.Kinetic
