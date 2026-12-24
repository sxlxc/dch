module

public import DCH.Parametric.SymbolicReplay
public import DCH.Parametric.SymbolicSpace
public import DCH.Parametric.KernelRounds

/-! The resident symbolic epoch. Its concrete fields comprise the
original primary, symbolic buckets, public owner table, and counters.
The unperturbed comparison heaps and prior journals occur only in Prop. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic IntervalTree IntervalTree.Maintenance Cslib.Algorithms.Lean
open scoped Classical
variable {σ : Type} {ops : Merger.Operations σ} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {V : Type} {E : ℕ→ℕ} {hs : Merger.Spec ops rep φ C} {hp : VerticalHeap V E}
  {j : ℕ} {b : TicketBook}

structure TaggedPhase (hs : Merger.Spec ops rep φ C) (hp : VerticalHeap V E) (b : TicketBook) (j : ℕ) where
  frame : Frame hs (Dynamic.OptimalPrimary hs) j
  idx : Sentinels.Symbolic.Mutable V
  owners : LineMap.Table
  deletes : ℕ
  spent : ℕ
  size : owners.size≤frame.epoch.count
  numbered : frame.epoch.head.directory.fresh=frame.epoch.count
  names : ∀ i p,frame.read i=some p → owners.find? (toLex p)=some i
  history : ∃ (s : Dynamic.Local hs hp b.decode b.tag j) (ps : List Point) (sc : List SCall) (cs : List SecondaryCall) (tm prim : ℕ),
    s.outer=frame ∧ SymbolicTrace s idx ps deletes sc cs spent tm prim ∧ (↑ps.toFinset : Set Point)⊆b.domain

namespace TaggedPhase
abbrev count (s : TaggedPhase hs hp b j) := s.frame.epoch.count
abbrev live (s : TaggedPhase hs hp b j) := s.frame.epoch.lines

def empty (hs : Merger.Spec ops rep φ C) (hp : VerticalHeap V E) (b : TicketBook) (j : ℕ) : TaggedPhase hs hp b j :=
  ⟨.empty hs (Dynamic.OptimalPrimary hs) j 0,Sentinels.Symbolic.empty hp,∅,0,0,le_rfl,rfl,
    by intro i p m;change none=some p at m;contradiction,
    ⟨_,[],[],[],0,0,rfl,.start 0,by simp⟩⟩

def rebase (s : TaggedPhase hs hp b j) {t : TicketBook} (e : b.Extends t) : TaggedPhase hs hp t j :=
  ⟨s.frame,s.idx,s.owners,s.deletes,s.spent,s.size,s.numbered,s.names,by
    obtain ⟨n,ps,sc,cs,tm,prim,fields,tr,scope⟩ := s.history
    obtain ⟨n',cs',tm',eq,r⟩ := (tr.reticket b.domain {i | i<b.next} scope
      (fun p m => ⟨(e.tag p m).symm,(b.named m).1⟩) (fun i m => (e.decode i m).symm)).2
    exact ⟨n',ps,sc,cs',tm',prim,eq.trans fields,r,scope.trans e.old⟩⟩

def allowance (s : TaggedPhase hs hp b j) := symbolicFee hs hp*((s.count+2^j)*j+s.deletes*(E (j^4))^2)
def balance (s : TaggedPhase hs hp b j) := s.allowance-s.spent

theorem funds (s : TaggedPhase hs hp b j) (big : 256≤j) (mon : Monotone E) : s.spent+s.balance=s.allowance := by
  obtain ⟨n,ps,sc,cs,tm,prim,fields,tr,_⟩ := s.history
  have count := tr.plain.volume.1.entries.1.counts.1
  have price := tr.arbitrary_epoch big mon
  change n.outer.epoch.count=ps.length at count
  rw [fields] at count
  exact Nat.add_sub_of_le (by simpa only [allowance,TaggedPhase.count,count] using price)

theorem empty_bank (s : TaggedPhase hs hp b j) (zero : s.count=0) : s.balance≤symbolicFee hs hp*(2^j*j) := by
  obtain ⟨n,ps,sc,cs,tm,prim,fields,tr,_⟩ := s.history
  obtain ⟨count,cards,_,_⟩ := tr.plain.volume.1.entries.1.counts
  change n.outer.epoch.count=ps.length at count
  rw [fields,show s.frame.epoch.count=0 from zero] at count
  have none : s.deletes=0 := by omega
  simpa only [balance,allowance,zero,none,Nat.zero_add,Nat.zero_mul,Nat.add_zero] using Nat.sub_le (symbolicFee hs hp*(2^j*j)) s.spent

theorem geom (s : TaggedPhase hs hp b j) :
    ∃ a : LocalPhase hs hp b.decode b.tag b.domain j,a.data.outer=s.frame ∧ a.index=s.owners := by
  obtain ⟨n,ps,sc,cs,tm,prim,fields,tr,sub⟩ := s.history
  exact ⟨⟨n,s.owners,fields.symm ▸ s.size,fields.symm ▸ s.numbered,fields.symm ▸ s.names,_,_,_,_,_,tr.plain,sub⟩,fields,rfl⟩

def find (s : TaggedPhase hs hp b j) (p : Point) : TimeM ℕ Bool :=
  let z := LineMap.lookup s.owners p
  ⟨decide (z.ret.bind s.frame.read=some p),z.time+3⟩

theorem find_ok (s : TaggedPhase hs hp b j) (p : Point) :
    ((s.find p).ret=true ↔ p∈s.live) ∧ (s.find p).time≤2*logBudget s.count+4 := by
  obtain ⟨a,fields,index⟩ := s.geom
  have h := a.find_ok p
  simpa only [LocalPhase.find,LocalPhase.live,LocalPhase.count,fields,index,find,live,count] using h

def scan (s : TaggedPhase hs hp b j) := LocalPhase.scan s.frame.read s.count
theorem scan_ok (s : TaggedPhase hs hp b j) :
    s.scan.ret.Nodup ∧ s.scan.ret.toFinset=s.live ∧ s.scan.ret.length≤s.count ∧ s.scan.time≤4*s.count+1 := by
  obtain ⟨a,fields,_⟩ := s.geom
  have h := a.surviving
  simp only [LocalPhase.survivors,LocalPhase.count,LocalPhase.live,fields] at h
  exact ⟨h.1,h.2.1,h.2.2,(LocalPhase.scan_ok ..).2⟩

theorem queries (s : TaggedPhase hs hp b j) (big : 256≤j) : Sentinels.Symbolic.QueryRep j hp s.live b.tag s.idx := by
  obtain ⟨n,ps,sc,cs,tm,prim,fields,tr,_⟩ := s.history
  simpa only [live,fields] using tr.queryRep big

def words (s : TaggedPhase hs hp b j) := s.frame.words+s.idx.words hp s.count+4*s.owners.size+6

theorem storage (s : TaggedPhase hs hp b j) (big : 256≤j) :
    s.words≤(1000000*(hp.factor+(Dynamic.OptimalPrimary hs).factor+(BlockState.primary hs).factor+1)+10)*(s.count+2^j+1) := by
  obtain ⟨n,ps,sc,cs,tm,prim,fields,tr,_⟩ := s.history
  have count := tr.plain.volume.1.entries.1.counts.1
  have price := tr.space big
  change n.outer.epoch.count=ps.length at count
  rw [fields] at count price
  rw [←count] at price
  have bound := s.size
  unfold words;change _≤(_+10)*(s.frame.epoch.count+2^j+1)
  unfold TaggedPhase.count
  have h := Nat.zero_le ((2:ℕ)^j)
  rw [Nat.add_mul];omega

end TaggedPhase
end DCH.Parametric.Outer.Catalog
