module

public import DCH.Parametric.TicketRebase

/-! The unrestricted online coordinate interface for the arbitrary-time
heap. It owns the bidirectional ticket map and retains the old ticket
when a previously deleted point is inserted again. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic IntervalTree IntervalTree.Maintenance Cslib.Algorithms.Lean
open scoped Classical
variable {σ : Type} {ops : Merger.Operations σ} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {V : Type} {E : ℕ→ℕ} {hs : Merger.Spec ops rep φ C} {hp : VerticalHeap V E}

structure Adaptive (hs : Merger.Spec ops rep φ C) (hp : VerticalHeap V E) where
  book : TicketBook
  raw : Historical hs hp book.decode book.tag book.domain
  allocated : book.next≤raw.history

namespace Adaptive

abbrev live (s : Adaptive hs hp) := s.raw.live
abbrev history (s : Adaptive hs hp) := s.raw.history
abbrev credit (s : Adaptive hs hp) := s.raw.credit

def empty (hs : Merger.Spec ops rep φ C) (hp : VerticalHeap V E) : Adaptive hs hp :=
  ⟨.empty,Historical.empty ..,le_rfl⟩

def words (s : Adaptive hs hp) := s.raw.words+s.book.words+2

theorem words_bound (s : Adaptive hs hp) : s.words≤(storageFactor hs hp*(2^256+3)+22)*(1+s.history) := by
  have a := s.raw.words_bound;have b := s.book.space;have c := s.allocated
  unfold words;change _≤_* (1+s.raw.history)
  nlinarith only [a,b,c,Nat.zero_le s.raw.history]

def insertFresh (s : Adaptive hs hp) (p : Point) (fresh : p∉s.live) : TimeM ℕ (Adaptive hs hp) :=
  let z := s.book.intern p
  let info := s.book.intern_ok p
  let phase := s.raw.rebase info.1
  let data := phase.registerAny p fresh (z.ret.named info.2.1).2 info.2.1
  let eq := (phase.registerAny_shape p fresh (z.ret.named info.2.1).2 info.2.1).1
  ⟨⟨z.ret,data.ret,eq ▸ info.2.2.1.trans (Nat.succ_le_succ s.allocated)⟩,z.time+data.time+2⟩

theorem insertFresh_shape (s : Adaptive hs hp) (p : Point) (fresh : p∉s.live) :
    let z := s.insertFresh p fresh
    z.ret.history=s.history+1 ∧ z.ret.live=Insert.insert p s.live := by
  let info := s.book.intern_ok p
  exact (s.raw.rebase info.1).registerAny_shape p fresh _ _

theorem insertFresh_paid (s : Adaptive hs hp) (p : Point) (fresh : p∉s.live)
    (sep : PairSeparated (s.book.intern p).ret.domain) (mon : Monotone E) :
    let z := s.insertFresh p fresh
    z.time+z.ret.credit≤s.credit+(Historical.addFactor hs hp+12)*logBudget (s.history+1) := by
  let t := s.book.intern p
  let info := s.book.intern_ok p
  let f := s.raw.rebase info.1
  let step := f.registerAny p fresh (t.ret.named info.2.1).2 info.2.1
  have old := Dynamic.pair_sub info.1.old sep
  have paid := (f.register_ok sep mon p fresh (t.ret.named info.2.1).2 info.2.1).2.2
  have drop := s.raw.rebase_paid info.1 old mon
  have look := info.2.2.2
  have le := Rebuild.logBudget_mono (s.allocated.trans (Nat.le_succ _))
  change logBudget s.book.next≤logBudget (s.history+1) at le
  have pos : 0<logBudget (s.history+1) := Nat.add_pos_left (by decide) _
  change t.time+step.time+2+step.ret.credit≤_
  change step.time+step.ret.credit≤f.credit+Historical.addFactor hs hp*logBudget (s.history+1) at paid
  change f.credit≤s.credit at drop
  change t.time≤4*logBudget s.book.next+6 at look
  rw [Nat.add_mul];omega

def insert (s : Adaptive hs hp) (p : Point) : TimeM ℕ (Adaptive hs hp) :=
  let q := s.raw.phase.find p
  if seen : q.ret=true then ⟨s,q.time+1⟩ else
    let z := s.insertFresh p (fun m => seen ((s.raw.phase.find_ok p).1.mpr m))
    ⟨z.ret,q.time+z.time+1⟩

theorem insert_shape (s : Adaptive hs hp) (p : Point) (fresh : p∉s.live) :
    let z := s.insert p
    z.ret.history=s.history+1 ∧ z.ret.live=Insert.insert p s.live := by
  have away := fun (eq : (s.raw.phase.find p).ret=true) => fresh ((s.raw.phase.find_ok p).1.mp eq)
  simp only [insert,dite_eq_right away];exact s.insertFresh_shape p fresh

theorem insert_paid (s : Adaptive hs hp) (p : Point) (fresh : p∉s.live)
    (sep : PairSeparated (s.book.intern p).ret.domain) (mon : Monotone E) :
    let z := s.insert p
    z.time+z.ret.credit≤s.credit+(Historical.addFactor hs hp+19)*logBudget (s.history+1) := by
  obtain ⟨found,work⟩ := s.raw.phase.find_ok p
  have away := fun (eq : (s.raw.phase.find p).ret=true) => fresh (found.mp eq)
  have paid := s.insertFresh_paid p fresh sep mon
  have bound := Rebuild.logBudget_mono (s.raw.bound.trans (Nat.le_succ _))
  change logBudget s.raw.phase.count≤logBudget (s.history+1) at bound
  have pos : 0<logBudget (s.history+1) := Nat.add_pos_left (by decide) _
  simp only [insert,dite_eq_right away]
  change (s.insertFresh p fresh).time+(s.insertFresh p fresh).ret.credit≤_ at paid
  rw [Nat.add_mul] at paid ⊢;omega

def remove (s : Adaptive hs hp) (p : Point) : TimeM ℕ (Adaptive hs hp) :=
  let q := s.raw.phase.find p
  if seen : q.ret=true then
    let step := s.raw.remove p ((s.raw.phase.find_ok p).1.mp seen)
    ⟨⟨s.book,step.ret,s.allocated⟩,q.time+step.time+1⟩
  else ⟨s,q.time+1⟩

theorem remove_shape (s : Adaptive hs hp) (p : Point) (live : p∈s.live) :
    let z := s.remove p
    z.ret.history=s.history ∧ z.ret.live=s.live.erase p := by
  have eq := (s.raw.phase.find_ok p).1.mpr live
  simp only [remove,dite_eq_left eq]
  let phase := s.raw.phase
  let hit := checkedRun (phase.hit p) (phase.LiveHit p) (phase.actual_hit p live)
  let drop := phase.data.outer.erase hit.ret.1.1 hit.ret.1.2 hit.ret.2.1 hit.ret.2.2.1 s.raw.large Rebuild.logBudget_mono
  exact ⟨rfl,drop.geometry.trans (congrArg (fun x => s.live.erase x) hit.ret.2.2.2)⟩

theorem remove_paid (s : Adaptive hs hp) (p : Point) (live : p∈s.live)
    (sep : PairSeparated s.book.domain) (mon : Monotone E) :
    let z := s.remove p
    z.time+z.ret.credit≤s.credit+(Historical.removeFactor hs hp+8)*(boost E s.history+1) := by
  obtain ⟨found,work⟩ := s.raw.phase.find_ok p
  have seen := found.mpr live
  have paid := (s.raw.remove_ok sep mon p live).2.2
  have bound := Rebuild.logBudget_mono s.raw.bound
  simp only [remove,dite_eq_left seen]
  change _+(s.raw.remove p live).time+1+(s.raw.remove p live).ret.credit≤_
  change logBudget s.raw.phase.count≤logBudget s.history at bound
  change (s.raw.remove p live).time+(s.raw.remove p live).ret.credit≤s.credit+Historical.removeFactor hs hp*(boost E s.history+1) at paid
  have floor_ : logBudget s.history≤boost E s.history := Nat.le_add_left ..
  rw [Nat.add_mul];omega

end Adaptive
end DCH.Parametric.Outer.Catalog
