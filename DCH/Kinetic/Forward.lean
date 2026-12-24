module

public import DCH.Kinetic.Cache

/-! A forward query with physical tournament edits, persistent cached records
and an actual secondary heap. The sorted event list is only a specification
for the block answers; no operation reads or constructs it. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic

open Rebuild Envelope Tournament Cslib.Algorithms.Lean

def ForwardAnswer {ι} {B : ι → Finset Point} {t u} (Q : Queue B t) (forward : t ≤ u)
    (prev : ∀ i, ∀ p ∈ upperVertices (B i), Previous (B i) p) (i : ι) :=
  Q.advance u forward (fun j => (walk (prev j) (Q.answers j) u forward).answer) i

theorem forward_keep {ι} {B : ι → Finset Point} {t u} (Q : Queue B t) (forward : t ≤ u)
    (prev : ∀ i, ∀ p ∈ upperVertices (B i), Previous (B i) p) (i : ι)
    (active : ↑u < (Q.answers i).expires) :
    record (ForwardAnswer Q forward prev i) = record (Q.answers i) := by
  simp only [ForwardAnswer,Queue.advance,active,dite_true,record_reuse]

structure Engine (H : Type) (h : ℕ) where
  events : Tree h
  records : Cache (Option Record) h
  secondary : H

def EngineRep {ι H D h} [Fintype ι] (A : Instance H D) (slots : Slots ι h) {blocks : ι → Finset Point} {t}
    (answer : ∀ i,RightAnswer (blocks i) t) (s : Secondary Point) (x : Engine H h) : Prop :=
  Valid x.events ∧ (∀ r, read x.events r = slots.atSlot (fun i => (answer i).expires) r) ∧
    (∀ r, x.records.get r = slots.payload (fun i => record (answer i)) r) ∧
    A.rep x.secondary s.held (some t) s.history ∧
    s.active = Finset.univ.image (fun i => (answer i).line) ∧ s.held ⊆ Finset.univ.biUnion blocks

def fromRecord {B t} (r : Record) (a : RightAnswer B t) (eq : r = record a) : RightAnswer B t :=
  ⟨⟨r.1,eq ▸ a.stored,eq ▸ a.active,r.2,eq ▸ a.future⟩,by change ↑t < r.2; simpa [eq,record] using a.later⟩

theorem fromRecord_eq {B t} (r : Record) (a : RightAnswer B t) (eq : r = record a) :
    fromRecord r a eq = a := by subst r; rfl

/-- Fetch the answer from its physical slot. The geometric certificate
for the cache is used only to prove validity of the retrieved fields. -/
def getAnswer {ι h} (slots : Slots ι h) {blocks : ι → Finset Point} {t}
    (answers : ∀ i, RightAnswer (blocks i) t) (c : Cache (Option Record) h)
    (ok : ∀ r, c.get r = slots.payload (fun i => record (answers i)) r) (i : ι) : RightAnswer (blocks i) t :=
  let val := c.get (slots.locate i)
  have hv : val = some (record (answers i)) := by simp [val,ok,Slots.payload,(slots.names _ i).2 rfl]
  fromRecord (val.get (by simp [hv])) (answers i) (by simp [hv])

theorem getAnswer_eq {ι h} (slots : Slots ι h) {blocks : ι → Finset Point} {t}
    (answers : ∀ i, RightAnswer (blocks i) t) (c : Cache (Option Record) h) (ok) (i : ι) :
    getAnswer slots answers c ok i = answers i := by unfold getAnswer; apply fromRecord_eq

def physicalQueue {ι h} (slots : Slots ι h) {blocks : ι → Finset Point} {t}
    (Q : Queue blocks t) (c : Cache (Option Record) h)
    (ok : ∀ r, c.get r = slots.payload (fun i => record (Q.answers i)) r) : Queue blocks t :=
  {Q with answers := getAnswer slots Q.answers c ok
          represents := by simpa only [getAnswer_eq] using Q.represents}

structure Advanced (H : Type) (h : ℕ) extends Engine H h where
  answer : Option Point
  metadata : Secondary Point
  handles : List (Route h)
  hops : ℕ
  steps : ℕ

/-- Shared event and secondary-heap updates. The callbacks are evaluated
at the physical routes returned by the expired-event tournament. -/
def processForward {ι H D h} (A : Instance H D) (slots : Slots ι h) {t : ℝ} (u : ℝ)
    (old : ι → Point) (new : ι → Record) (future : ∀ i, ↑u < (new i).2) (visits : ι → ℕ)
    (s : Secondary Point) (x : Engine H h) (valid : Valid x.events)
    (stored : A.rep x.secondary s.held (some t) s.history) : Advanced H h :=
  let ev := register slots (fun i => (new i).2) x.events valid u future
  let ks := ev.popped.filterMap slots.owner
  let cache := x.records.install (slots.payload new) ev.popped
  let st : Store A (some t) s := ⟨x.secondary,stored⟩
  let edited := refreshData old (fun i => (new i).1) st ks
  let ns := (refresh old (fun i => (new i).1) s ks).after
  let ans := A.query edited.ret.data u
  let hops := (ks.map visits).sum
  ⟨⟨ev.after,cache.ret,ans.ret.1⟩,ans.ret.2,ns,ev.popped,hops,
    ev.steps+cache.time+edited.time+ans.time+(6*h+16)*ks.length+16*hops⟩

/-- Four passes use physical slots to refresh the event key, cached
record, old and new secondary handles. The scan charge covers recomputation
of the same predecessor path in those passes. -/
def forwardData {ι H D h} [Fintype ι] (A : Instance H D) (slots : Slots ι h)
    {blocks : ι → Finset Point} {t u} (Q : Queue blocks t) (hu : t ≤ u)
    (prev : ∀ i, ∀ p ∈ upperVertices (blocks i), Previous (blocks i) p)
    (s : Secondary Point) (x : Engine H h) (valid : EngineRep A slots Q.answers s x) : Advanced H h :=
  let P := physicalQueue slots Q x.records valid.2.2.1
  let new := ForwardAnswer P hu prev
  processForward A slots u (fun i => (P.answers i).line) (fun i => record (new i)) (fun i => (new i).later)
    (fun i => (walk (prev i) (P.answers i) u hu).arrivals.length) s x valid.1 valid.2.2.2.1

end DCH.Kinetic
