module

public import DCH.Parametric.KernelGrowth
public import DCH.Queries.Stores
import Mathlib.Tactic

/-! Complete growth compiler for a fixed-epoch arbitrary-time heap.
It yields a public directional heap with the deletion recurrence of
Theorem 8 and worst-case upper-hull contact queries. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.EpochUpdates
open Kinetic IntervalTree Outer.Catalog Cslib.Algorithms.Lean
open scoped Classical
variable {S : ℕ→Type} {E : ℕ→ℕ} {K : EpochUpdates S E}

def Store.insert (s : K.Store) (p : Point) : TimeM ℕ K.Store :=
  let q := K.find s.data p
  if hit : q.ret=true then ⟨s,q.time+1⟩ else
    let z := s.add p (fun m => hit ((K.find_ok s.data p s.large).1.mpr m))
    ⟨z.ret,q.time+z.time+1⟩

def Store.delete (s : K.Store) (p : Point) : TimeM ℕ K.Store :=
  let q := K.find s.data p
  if hit : q.ret=true then
    let z := s.remove p ((K.find_ok s.data p s.large).1.mp hit)
    ⟨z.ret,q.time+z.time+1⟩
  else ⟨s,q.time+1⟩

def heapFactor (K : EpochUpdates S E) :=
  K.addFactor+K.eraseFactor+K.factor*(2^256+600)+5

theorem Store.level_cost (s : K.Store) : K.factor*(s.exponent+1)≤(257*K.factor)*logBudget s.history := by
  have lg := (congrArg (·+1) s.level).le.trans (epochIndex_log _)
  exact (Nat.mul_le_mul_left K.factor lg).trans_eq (by ring)

theorem Store.insert_spec (s : K.Store) (p : Point) (fresh : p∉s.live) :
    let z := s.insert p
    z.ret.history=s.history+1 ∧ z.ret.live=Insert.insert p s.live ∧
      z.time+z.ret.credit≤s.credit+heapFactor K*logBudget (s.history+1) := by
  have q := K.find_ok s.data p s.large
  have no := fun eq => fresh (q.1.mp eq)
  have ok := s.add_ok p fresh
  have work := q.2.trans s.level_cost
  have grow := Nat.mul_le_mul_left (257*K.factor) (Rebuild.logBudget_mono (Nat.le_succ s.history))
  have pos : 1≤logBudget (s.history+1) := Nat.le_add_right ..
  simp only [Store.insert,dite_eq_right no]
  refine ⟨ok.1,ok.2.1,?_⟩
  have paid := ok.2.2
  change (s.add p fresh).time+(s.add p fresh).ret.credit≤_ at paid
  have allowance : heapFactor K≥K.addFactor+257*K.factor+1 := by unfold heapFactor;omega
  have enough := Nat.mul_le_mul_right (logBudget (s.history+1)) allowance
  rw [Nat.succ_eq_add_one] at grow
  nlinarith only [paid,work,grow,enough,pos]

theorem Store.delete_spec (s : K.Store) (p : Point) (present : p∈s.live) (mon : Monotone E) :
    let z := s.delete p
    z.ret.history=s.history ∧ z.ret.live=s.live.erase p ∧
      z.time+z.ret.credit≤s.credit+heapFactor K*(boost E s.history+1) := by
  have q := K.find_ok s.data p s.large
  have ok := s.remove_ok p present mon
  have work := q.2.trans s.level_cost
  have nt : logBudget s.history≤boost E s.history+1 := Nat.le_trans (Nat.le_add_left ..) (Nat.le_succ _)
  have enough := Nat.mul_le_mul_left (257*K.factor) nt
  simp only [Store.delete,dite_eq_left (q.1.mpr present)]
  refine ⟨ok.1,ok.2.1,?_⟩
  have paid := ok.2.2
  change (s.remove p present).time+(s.remove p present).ret.credit≤_ at paid
  have allowance : heapFactor K≥K.eraseFactor+257*K.factor+1 := by unfold heapFactor;omega
  have funds := Nat.mul_le_mul_right (boost E s.history+1) allowance
  nlinarith only [funds,enough,work,paid,Nat.zero_le (boost E s.history)]

theorem Store.space_spec (s : K.Store) : K.space s.data+4≤heapFactor K*(1+s.history) := by
  have sp := K.space_ok s.data s.large
  have cap : 2^s.exponent≤2^256+s.history := s.level ▸ epochIndex_space _
  have count := s.fits
  have f : K.count s.data+2^s.exponent+1≤(2^256+3)*(1+s.history) := by
    nlinarith only [cap,count,Nat.zero_le (2^256*s.history)]
  have mul := Nat.mul_le_mul_left K.factor f
  have allowance : K.factor*(2^256+3)+4≤heapFactor K := by unfold heapFactor;omega
  have more := Nat.mul_le_mul_right (1+s.history) allowance
  nlinarith only [sp,mul,more,Nat.zero_le s.history]

theorem directed_vertical {B : Finset Point} {x : ℝ} {a : Option Point} (ok : DirectionalAnswer B x a) :
    VerticalAnswer B x a := by cases a with | none => exact ok | some _ => exact ⟨ok.1,ok.2.1⟩

def compile (K : EpochUpdates S E) (mon : Monotone E)
    (search : {j : ℕ}→S j→ℝ→TimeM ℕ (Option Point))
    (correct : ∀ {j} (s : S j) x,256≤j → VerticalAnswer (K.lines s) x (search s x).ret ∧ (search s x).time≤K.factor*(j+1)) :
    VerticalHeap K.Store (boost E) where
  rep s B n := s.live=B ∧ s.history=n
  empty := Store.empty K
  insert := Store.insert
  delete := Store.delete
  vertical s x := search s.data x
  potential := Store.credit
  space s := K.space s.data+4
  factor := heapFactor K
  empty_rep := ⟨(K.init_ok 256 le_rfl).2.1,rfl⟩
  empty_credit := rfl
  space_bound := by rintro s _ _ ⟨rfl,rfl⟩;exact s.space_spec
  insert_ok := by
    rintro s _ _ ⟨rfl,rfl⟩ p fresh
    have ok := s.insert_spec p fresh;exact ⟨⟨ok.2.1,ok.1⟩,ok.2.2⟩
  delete_ok := by
    rintro s _ _ ⟨rfl,rfl⟩ p present
    have ok := s.delete_spec p present mon;exact ⟨⟨ok.2.1,ok.1⟩,ok.2.2⟩
  vertical_ok := by
    rintro s _ _ ⟨rfl,rfl⟩ x
    have ⟨answer,pay⟩ := correct s.data x s.large
    have bound : 257*K.factor≤heapFactor K := by unfold heapFactor;omega
    exact ⟨answer,pay.trans (s.level_cost.trans (Nat.mul_le_mul_right _ bound))⟩

end DCH.Parametric.EpochUpdates

namespace DCH.Parametric.EpochKernel
open Kinetic IntervalTree Outer.Catalog Cslib.Algorithms.Lean
open scoped Classical
variable {S : ℕ→Type} {E : ℕ→ℕ}

abbrev Store (K : EpochKernel S E) := K.toEpochUpdates.Store

def heap (K : EpochKernel S E) (mon : Monotone E) : Heap K.Store (boost E) where
  toVerticalHeap := K.toEpochUpdates.compile mon K.vertical (fun s x large =>
    let ok := K.vertical_ok s x large
    ⟨EpochUpdates.directed_vertical ok.1,ok.2⟩)
  contact s p := K.contact s.data p
  contact_ok := by
    rintro s _ _ ⟨rfl,rfl⟩ p
    have ⟨answer,pay⟩ := K.contact_ok s.data p s.large
    have bound : 257*K.factor≤EpochUpdates.heapFactor K.toEpochUpdates := by unfold EpochUpdates.heapFactor;omega
    exact ⟨answer,pay.trans (s.level_cost.trans (Nat.mul_le_mul_right _ bound))⟩

theorem directional (K : EpochKernel S E) (mon : Monotone E) : Primal.Stores.Directional (K.heap mon) := by
  rintro s B n ⟨rfl,rfl⟩ t;exact (K.vertical_ok s.data t s.large).1

end DCH.Parametric.EpochKernel
