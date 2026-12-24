module

public import DCH.Parametric.TaggedUpdates

/-! The concrete arbitrary-input, arbitrary-time fixed-epoch kernel for
the parametric heap bootstrap. Each epoch assigns its own tickets, and
the global rebuilding compiler issues new tickets when copying survivors. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic IntervalTree Cslib.Algorithms.Lean
open scoped Classical
variable {σ : Type} {ops : Merger.Operations σ} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {V : Type} {E : ℕ→ℕ} {hs : Merger.Spec ops rep φ C} {hp : VerticalHeap V E}
  {j : ℕ}

structure Tagged (hs : Merger.Spec ops rep φ C) (hp : VerticalHeap V E) (j : ℕ) where
  book : TicketBook
  data : TaggedPhase hs hp book j
  allocated : book.next≤data.count

namespace Tagged

def init (hs : Merger.Spec ops rep φ C) (hp : VerticalHeap V E) (j : ℕ) : TimeM ℕ (Tagged hs hp j) :=
  ⟨⟨.empty,TaggedPhase.empty hs hp .empty j,le_rfl⟩,setupCost j+6⟩

def space (s : Tagged hs hp j) := s.data.words+s.book.words+2

def factor (hs : Merger.Spec ops rep φ C) (hp : VerticalHeap V E) :=
  symbolicFee hs hp+1000000*(hp.factor+(Dynamic.OptimalPrimary hs).factor+(BlockState.primary hs).factor+1)+40*(36*hp.factor+13)+4000

theorem init_ok (hs : Merger.Spec ops rep φ C) (hp : VerticalHeap V E) (j : ℕ) (big : 256≤j) :
    (init hs hp j).ret.data.count=0 ∧ (init hs hp j).ret.data.live=∅ ∧ (init hs hp j).time≤factor hs hp*2^j := by
  have cap := (epoch_storage big).2
  have enough : 2000≤factor hs hp := by unfold factor;omega
  have mul := Nat.mul_le_mul_right (2^j) enough
  have h := Nat.one_le_pow j 2 (by decide)
  refine ⟨rfl,rfl,?_⟩
  change 20*(2^(epochHeight j)*(epochHeight j+1))+1+6≤_
  omega

theorem words_bound (s : Tagged hs hp j) (big : 256≤j) : s.space≤factor hs hp*(s.data.count+2^j+1) := by
  let W := 1000000*(hp.factor+(Dynamic.OptimalPrimary hs).factor+(BlockState.primary hs).factor+1)
  have bound := s.data.storage big
  have map := s.book.space
  have enough : W+20≤factor hs hp := by unfold W factor;omega
  have mul := Nat.mul_le_mul_right (s.data.count+2^j+1) enough
  have n := s.allocated
  have h := Nat.zero_le ((2:ℕ)^j)
  change s.data.words≤(W+10)*(s.data.count+2^j+1) at bound
  unfold space
  nlinarith only [bound,map,mul,n,h]

theorem logarithm (s : Tagged hs hp j) : logBudget s.data.count≤j+3 :=
  (Rebuild.logBudget_mono s.data.frame.epoch.capacity).trans (log_capacity (j+1))

def add (s : Tagged hs hp j) (p : Point) (big : 256≤j) (room : s.data.count+1≤2^(j+1)) (fresh : p∉s.data.live) : TimeM ℕ (Tagged hs hp j) :=
  let t := s.book.intern p
  let a := s.book.intern_ok p
  let phase := s.data.rebase a.1
  let v := phase.install p big room fresh a.2.1
  let count := (phase.frame.add p big room fresh).count
  ⟨⟨t.ret,v.ret,(a.2.2.1.trans (Nat.succ_le_succ s.allocated)).trans_eq count.symm⟩,t.time+v.time+2⟩

theorem add_ok (s : Tagged hs hp j) (p : Point) (big room fresh) (mon : Monotone E) :
    let v := s.add p big room fresh
    v.ret.data.count=s.data.count+1 ∧ v.ret.data.live=Insert.insert p s.data.live ∧
      v.time+v.ret.data.balance≤s.data.balance+factor hs hp*(j+1) := by
  let a := s.book.intern_ok p
  let b := s.data.rebase a.1
  let r := b.install p big room fresh a.2.1
  have z := b.install_ok p big room fresh a.2.1 mon
  have cost := a.2.2.2
  have log := (Rebuild.logBudget_mono s.allocated).trans s.logarithm
  have before := s.logarithm
  have enough : symbolicFee hs hp+100≤factor hs hp := by unfold factor;omega
  have more := Nat.mul_le_mul_right (j+1) enough
  change r.ret.count=b.count+1 ∧ r.ret.live=Insert.insert p b.live ∧ r.time+r.ret.balance≤s.data.balance+symbolicFee hs hp*j+2*logBudget s.data.count+5 at z
  refine ⟨z.1,z.2.1,?_⟩
  change (s.book.intern p).time+r.time+2+r.ret.balance≤_
  nlinarith only [z.2.2,cost,log,before,more,Nat.zero_le (symbolicFee hs hp),Nat.zero_le j]

def erase (s : Tagged hs hp j) (p : Point) (big : 256≤j) (mem : p∈s.data.live) : TimeM ℕ (Tagged hs hp j) :=
  let z := s.data.remove p big mem
  let k := checkedRun (s.data.hit p) (s.data.LiveHit p) (s.data.actual_hit p mem)
  let count := (s.data.frame.erase k.ret.1.1 k.ret.1.2 k.ret.2.1 k.ret.2.2.1 big Rebuild.logBudget_mono).count
  ⟨⟨s.book,z.ret,s.allocated.trans_eq count.symm⟩,z.time+1⟩

theorem erase_ok (s : Tagged hs hp j) (p : Point) (big mem) (mon : Monotone E) :
    let v := s.erase p big mem
    v.ret.data.count=s.data.count ∧ v.ret.data.live=s.data.live.erase p ∧
      v.time+v.ret.data.balance≤s.data.balance+factor hs hp*((j+1)+(E (j^4))^2) := by
  let ret := s.data.remove p big mem
  have z := s.data.remove_ok p big mem mon
  have log := s.logarithm
  have enough : symbolicFee hs hp+100≤factor hs hp := by unfold factor;omega
  have more := Nat.mul_le_mul_right ((j+1)+(E (j^4))^2) enough
  change _ ∧ _ ∧ ret.time+ret.ret.balance≤s.data.balance+symbolicFee hs hp*(E (j^4))^2+2*logBudget s.data.count+6 at z
  refine ⟨z.1,z.2.1,?_⟩
  change ret.time+1+ret.ret.balance≤_
  nlinarith only [z.2.2,log,more,Nat.zero_le (symbolicFee hs hp*(j+1)),Nat.zero_le j,Nat.zero_le ((E (j^4))^2)]

def directed (s : Tagged hs hp j) (x : ℝ) :=
  s.data.idx.tree.root.descend (fun u => hp.vertical (s.data.idx.db.heaps u).heap x) (directedLower x) x

def contact (source : Heap V E) (s : Tagged hs source.toVerticalHeap j) (p : Point) :=
  s.data.idx.tree.root.contact (fun u => source.contact (s.data.idx.db.heaps u).heap p) p none

theorem query_factor (hs : Merger.Spec ops rep φ C) (hp : VerticalHeap V E) : 40*(36*hp.factor+13)≤factor hs hp := by unfold factor;omega

def updates (hs : Merger.Spec ops rep φ C) (source : VerticalHeap V E) (mon : Monotone E) :
    EpochUpdates (Tagged hs source) E where
  factor := factor hs source
  count s := s.data.count
  lines s := s.data.live
  potential s := s.data.balance
  space := space
  init := init hs source
  find s := s.data.find
  add := add
  erase := erase
  scan s := s.data.scan
  init_ok := init_ok hs source
  empty_bank := by
    intro j s big zero
    exact (s.data.empty_bank zero).trans (Nat.mul_le_mul (by unfold factor;omega) (Nat.mul_le_mul_left _ (Nat.le_succ j)))
  space_ok := words_bound
  find_ok := by
    intro j s p big
    have z := s.data.find_ok p
    have le : 20≤factor hs source := by unfold factor;omega
    have m := Nat.mul_le_mul_right (j+1) le
    exact ⟨z.1,by have := s.logarithm;omega⟩
  add_ok s p big room fresh := s.add_ok p big room fresh mon
  erase_ok s p big hit := s.erase_ok p big hit mon
  scan_ok := by
    intro j s big
    obtain ⟨a,b,c,t⟩ := s.data.scan_ok
    have le : 4≤factor hs source := by unfold factor;omega
    have m := Nat.mul_le_mul_right (s.data.count+1) le
    exact ⟨a,b,c,by omega⟩

def kernel (hs : Merger.Spec ops rep φ C) (source : Heap V E) (dir : Primal.Stores.Directional source) (mon : Monotone E) :
    EpochKernel (Tagged hs source.toVerticalHeap) E where
  toEpochUpdates := updates hs source.toVerticalHeap mon
  vertical := directed
  contact := contact source
  vertical_ok := by
    intro j s x big
    obtain ⟨answer,time⟩ := (s.data.queries big).directional source.vertical x (fun valid bound =>
      ⟨dir valid x,(source.vertical_ok valid x).2.trans (Nat.mul_le_mul_left _ (Rebuild.logBudget_mono bound))⟩)
    exact ⟨answer,time.trans ((Nat.mul_assoc ..).symm.le.trans (Nat.mul_le_mul (query_factor ..) (Nat.le_succ _)))⟩
  contact_ok := by
    intro j s p big
    obtain ⟨answer,time⟩ := (s.data.queries big).contact p
    exact ⟨answer,time.trans ((Nat.mul_assoc ..).symm.le.trans (Nat.mul_le_mul (query_factor ..) (Nat.le_succ _)))⟩

end Tagged
end DCH.Parametric.Outer.Catalog
