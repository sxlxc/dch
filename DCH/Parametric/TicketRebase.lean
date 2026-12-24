module

public import DCH.Parametric.TicketReplay

/-! Extending the online ticket map changes proof fields only. The
existing primary, mutable secondary, coordinate map, epoch number and
global counters pass directly to the new state. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic IntervalTree IntervalTree.Maintenance Cslib.Algorithms.Lean
open scoped Classical
variable {σ : Type} {ops : Merger.Operations σ} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {V : Type} {E : ℕ→ℕ} {hs : Merger.Spec ops rep φ C} {hp : VerticalHeap V E}
  {b b' : TicketBook} {j : ℕ}

theorem LocalPhase.rebased_fields (s : LocalPhase hs hp b.decode b.tag b.domain j) (e : b.Extends b') :
    (∀ p∈s.live,b'.decode (b'.tag p)=p) ∧
    Stage (degree j) hp b'.decode b'.tag s.data.index (s.live.image b'.tag)
      (payloads (s.data.outer.store.views s.data.outer.valid)) := by
  obtain ⟨ps,d,cs,w,prim,trace,allowed⟩ := s.history
  obtain ⟨t,_,r,_⟩ := trace.replay (e.agrees.weaken allowed)
  have same := s.data
  change (∀ p∈s.data.outer.epoch.lines,_) ∧ Stage _ _ _ _ s.data.index (s.data.outer.epoch.lines.image _) _
  rw [r.outer,r.index];exact ⟨t.tickets,t.staged⟩

def LocalPhase.rebase (s : LocalPhase hs hp b.decode b.tag b.domain j) (e : b.Extends b') :
    LocalPhase hs hp b'.decode b'.tag b'.domain j :=
  let ok := s.rebased_fields e
  let t : Dynamic.Local hs hp b'.decode b'.tag j := ⟨s.data.outer,s.data.index,ok.1,ok.2⟩
  ⟨t,s.index,s.size,s.numbered,s.names,by
    obtain ⟨ps,d,cs,w,prim,trace,allowed⟩ := s.history
    obtain ⟨t',cs',r,tr⟩ := trace.replay (e.agrees.weaken allowed)
    have eq : t'=t := Dynamic.Same.ext ⟨r.outer.symm,r.index.symm⟩
    exact ⟨ps,d,cs',w,prim,eq ▸ tr,allowed.trans e.old⟩⟩

theorem LocalPhase.rebase_paid (s : LocalPhase hs hp b.decode b.tag b.domain j) (e : b.Extends b')
    (gen : PairSeparated b.domain) (big : 256≤j) (mon : Monotone E) : (s.rebase e).balance≤s.balance :=
  Dynamic.reserve_relabel e.old ⟨rfl,rfl⟩ e.agrees (s.funded gen big mon)

def Historical.rebase (s : Historical hs hp b.decode b.tag b.domain) (e : b.Extends b') :
    Historical hs hp b'.decode b'.tag b'.domain :=
  ⟨s.history,s.exponent,s.phase.rebase e,s.exponent_eq,s.bound⟩

theorem Historical.rebase_paid (s : Historical hs hp b.decode b.tag b.domain) (e : b.Extends b') (gen : PairSeparated b.domain)
    (mon : Monotone E) : (s.rebase e).credit≤s.credit := by
  by_cases z : s.history=0
  · simp [credit,rebase,z]
  · change (if s.history=0 then 0 else _ + _) ≤ (if s.history=0 then 0 else _+_)
    simp only [z,ite_false];exact Nat.add_le_add_right (s.phase.rebase_paid e gen s.large mon) _

end DCH.Parametric.Outer.Catalog
