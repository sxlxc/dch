module

public import DCH.Merger.Machine.ReplaceTapeFront
public import DCH.Merger.Machine.ReplaceTapeBack

/-! Representation shared by the input and output of labelled renewal. The two reached source fields are sufficient for another pair of shortcut scans. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts
open ReverseJobs
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
variable {x : Opened s u p L} {r : RepairTrace x} {csp handle : ℕ}

variable {edge : Fields} {tags : Point → EdgeNames}

variable {store : CutStore} {fixed : Point → EdgeNames} {sweep : Sweep} {N : Finset Shortcut}

open ClipAccess
variable {img : SourceImage (I.replace d p L)} {newTags newFixed : Point → EdgeNames}

variable {a : IndexedArchive u.table x.next N} {updated : CutStore} {initial : Point → EdgeNames}

variable {X : Finset Point} {table : CandidateTable X} {other : CandidateTable (I.side d).toFinset}
  {K : Finset Shortcut} {start : ℕ} {selected : Point → ℕ}

structure IndexedArchive.Taped (a : IndexedArchive table other K) (store : CutStore) (s : SourceImage I)
    (start : ℕ) (selected : Point → ℕ) (tags fixed : Point → EdgeNames) : Prop where
  base : a.PairedRep (d:=d) store s start selected
  forward : ∀p∈UpperChain (discretize V a.G),NamesAt (cells d s.A s.B) p (tags p)
  reverse : ∀p∈UpperChain (discretize X K),NamesAt (cells (!d) s.A s.B) p (fixed p)

theorem Slab.Resident.taped (resident : u.Resident s)
    (placement : OwnerLayout I d u.start u.rows u.selected u.owners)
    (inc : Incidences u.ranges edge) (stored : store.Linked s d u.K fixed) :
    ∃initial,(u.archive edge).Taped (d:=d) store s u.start u.selected initial fixed ∧
      (UpperChain (discretize V u.G)).map initial=u.labels := by
  obtain ⟨initial,attached,read_⟩ := ClipAccess.tags (upperChain_increasing _) resident.labels
  exact ⟨initial,⟨resident.paired placement inc stored,read_,stored.2⟩,attached⟩

theorem RepairTrace.ForwardStep.cells_after
    (step : r.ForwardStep img edge tags handle lo hi reuse csp) (e : Bool) :
    cells e img.A img.B=x.post.chain e := by
  have sameA := step.housed.2.2.2.2.2.1
  have sameB := step.housed.2.2.2.2.2.2.1
  rw [sameA,sameB]
  cases e <;> rfl

structure RepairTrace.TapeWrites (r : RepairTrace x) (edge : Fields) (tags : Point → EdgeNames)
    (store : CutStore) (fixed : Point → EdgeNames) (sweep : Sweep)
    (a : IndexedArchive u.table x.next N) (newTags newFixed : Point → EdgeNames) : Prop where
  front : r.FrontTape edge tags a.G newTags
  back : x.BackTape store fixed sweep N newFixed

theorem RepairTrace.ForwardStep.writes (step : r.ForwardStep img edge tags handle lo hi reuse csp)
    (back : r.ReverseStep store fixed sweep N) (resident : u.Resident s)
    (inc : Incidences u.ranges edge) (stored : store.Linked s d u.K fixed)
    (linked : r.BothConnected edge tags store fixed sweep a updated)
    (base : a.PairedRep (d:=d) updated img u.start u.selected) :
    (∃newTags newFixed,r.TapeWrites edge tags store fixed sweep a newTags newFixed ∧
      a.Taped (d:=d) updated img u.start u.selected newTags newFixed) ∧
      (r.frontDraw edge tags).time≤104*(r.forwardCall edge tags).time ∧
      (x.backDraw store fixed sweep).time≤104*(x.sweepCall store fixed sweep).time := by
  obtain ⟨prior,old,now,_,rfl⟩ := linked.2.2.1
  obtain ⟨⟨left,front⟩,cost⟩ := step.frontTape resident inc old
  obtain ⟨⟨right,back_⟩,paid⟩ := back.backTape step.checked stored
  refine ⟨⟨left,right,⟨front,back_⟩,base,?_,?_⟩,cost,paid⟩
  · rw [step.cells_after]
    exact front.ready
  · rw [step.cells_after]
    exact back_.ready

end DCH.Merger.Physical.PaperReplace
