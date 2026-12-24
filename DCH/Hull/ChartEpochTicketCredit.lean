module

public import DCH.Hull.ChartEpochTicketCosts
import Mathlib.Tactic

/-! The least unspent allowance across compatible histories is a potential on the current state. Extension of a minimizing witness pays for the very next command list. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}

open Buckets (Config)
open Buckets.Stream (inserted schedule removed)
open Maintenance Perturb Filter
open Sentinels.Symbolic (Report editReal retired powers)
namespace Terminal

variable {c : Config} {idx : Buckets.Epoch} {cs : List SCall} {cmd : SCall}
  {ids : List ℕ} {rs : List Sentinels.Symbolic.Report}
  {v : ℝ → Point → Point} {getId : ℝ → Point → ℕ}

local notation "base" => baseHeap.toVerticalHeap

variable {b t : TicketBook} {M past : ℕ}
  {s : TaggedPhase hs base b j} {a : State hs baseHeap j}

def leftOver (s : TaggedPhase hs base b j) (M x : ℕ) :=
  ∃past, accrued s M past ∧ x=allotment s M-past

theorem leftOver.exists (s : TaggedPhase hs base b j) (M : ℕ) : ∃x,leftOver s M x := by
  obtain ⟨p,h⟩ := accrued.exists s M
  exact ⟨_,p,h,rfl⟩

def extraCredit (a : State hs baseHeap j) (M : ℕ) :=
  Nat.find (leftOver.exists a.data M)

def supplement (M : ℕ) (a : State hs baseHeap j) (idx : Buckets.Epoch) (cs : List SCall) :=
  invoice M (bookConfig a.book j) idx cs

theorem extraCredit.min (a : State hs baseHeap j) (M : ℕ) (big : 256≤j) :
    ∃past,accrued a.data M past ∧ past+extraCredit a M=allotment a.data M := by
  have cert : leftOver a.data M (extraCredit a M) := Nat.find_spec (leftOver.exists a.data M)
  obtain ⟨p,h,eq⟩ := cert
  exact ⟨p,h,by rw [eq];exact Nat.add_sub_of_le (h.le big)⟩

theorem extraCredit.bound (a : State hs baseHeap j) (h : accrued a.data M past) (big : 256≤j) :
    past+extraCredit a M≤allotment a.data M := by
  have le : extraCredit a M≤allotment a.data M-past :=
    Nat.find_min' (leftOver.exists a.data M) ⟨past,h,rfl⟩
  exact (Nat.add_le_add_left le past).trans_eq (Nat.add_sub_of_le (h.le big))

theorem extraCredit.zero (a : State hs baseHeap j) (M : ℕ) (big : 256≤j)
    (first : a.data.count=0) (none : a.data.deletes=0) : extraCredit a M=0 := by
  obtain ⟨p,_,funds⟩ := extraCredit.min a M big
  simp only [allotment,first,none,zero_mul,add_zero,mul_zero] at funds
  omega

theorem extraCredit.add (a : State hs baseHeap j) (M : ℕ) (p : Point) (big : 256≤j) (room fresh) :
    let b := (a.add p big room fresh).ret
    let job := emitAdd a p big room fresh
    supplement M b a.data.idx job.journal.ret+extraCredit b M≤extraCredit a M+extraRate M*j := by
  let b := (a.add p big room fresh).ret
  let job := emitAdd a p big room fresh
  obtain ⟨prior,h,old⟩ := extraCredit.min a M big
  have ok := a.book.intern_ok p
  have step : accrued b.data M (prior+supplement M b a.data.idx job.journal.ret) :=
    (h.extend ok.1).install p big room fresh ok.2.1
  have next := extraCredit.bound b step big
  have count : b.data.count=a.data.count+1 := (a.add_ok p big room fresh base_mono).1
  have more : allotment b.data M=allotment a.data M+extraRate M*j := by
    unfold allotment
    rw [count,show b.data.deletes=a.data.deletes from rfl]
    ring
  rw [more,←old] at next
  rw [Nat.add_assoc,Nat.add_assoc] at next
  exact Nat.le_of_add_le_add_left next

theorem extraCredit.erase (a : State hs baseHeap j) (M : ℕ) (p : Point) (big : 256≤j) (mem) :
    let b := (a.erase p big mem).ret
    let job := emitErase a p big mem
    supplement M b a.data.idx job.journal.ret+extraCredit b M≤
      extraCredit a M+extraRate M*(baseCost (j^4))^2 := by
  let b := (a.erase p big mem).ret
  let job := emitErase a p big mem
  obtain ⟨prior,h,old⟩ := extraCredit.min a M big
  have step : accrued b.data M (prior+supplement M b a.data.idx job.journal.ret) :=
    h.remove p big mem
  have next := extraCredit.bound b step big
  have count : b.data.count=a.data.count := (a.erase_ok p big mem base_mono).1
  have more : allotment b.data M=allotment a.data M+extraRate M*(baseCost (j^4))^2 := by
    unfold allotment
    rw [count,show b.data.deletes=a.data.deletes+1 from rfl]
    ring
  rw [more,←old] at next
  rw [Nat.add_assoc,Nat.add_assoc] at next
  exact Nat.le_of_add_le_add_left next

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
