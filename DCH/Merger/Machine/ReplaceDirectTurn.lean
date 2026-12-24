module

public import DCH.Merger.Machine.ReplaceDirectStep

import Mathlib.Tactic

/-! Switch the active side by swapping the roots of the two cut stores, the pins and the two edge and lost-event fields. Both logical views use exactly the same source heap, slots and public marker addresses. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts ReverseJobs
open ReversePatch
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)


namespace Direct

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
  {x : Opened s u p L} {csp handle : ℕ} {slice : RepairSlice x}

open ClipAccess
variable {X Y : Finset Point} {w : Model I d X} {v : Model I d (I.side (!d)).toFinset}
local notation "changes_" => LegalReplace I d p L
local notation "editIn_" => Model.Interior w p lo hi
local notation "contactIn_" => Model.Contact w lo hi
local notation "bases_" => basesOf (SourceImage.A (Model.source w)) (SourceImage.B (Model.source w))

variable {a : Archive v.other v.table v.K v.G}
local notation "rotated_" => Exchange.Reoriented (Archive.main (Model.arc v)) (Archive.rev (Model.arc v))
  (Archive.main a) (Archive.rev a)

namespace Model

/-- The view change has no constructor allocating an archive. Its
index describes the existing payload in the opposite order. -/
local notation "flipped_" => (Model.mk (d:=!d) (X:=V) (Model.source v)
  (Model.other v) (Model.table v) (Model.K v) (Model.G v) a (Model.fixed v) (Model.moving v)
  (Model.links v) (Spine.PinTables.exchange (Model.pins v)) (Model.markers v) (Spine.Cache.turn (Model.cache v)))

theorem flip_phi (ok : v.Valid) (same : rotated_) (csp : ℕ) :
    (flipped_).phi csp≤v.phi csp := by
  obtain ⟨one,two,lower,eq⟩ := same.account ok.ready
  change balance I (!d) a.main.selected (a.rev.selections.image PointCertificate.origin)
    a.main.energy a.rev.energy csp (Spine.credit a.main a.rev)≤_
  unfold phi
  rw [balance_swap I d,one,two,eq,Spine.credit_turn same.toSwapped]
  unfold balance directPotential dualPotential replacementPotential reserve archivePotential
  gcongr

theorem flip_valid (ok : v.Valid) (same : rotated_) : (flipped_).Valid := by
  have fixed : v.moving.Valid (cells (!(!d)) v.source.A v.source.B) V v.G := by
    rw [Bool.not_not]
    exact ok.moving
  refine ⟨by rw [Bool.not_not],ok.bridge,ok.eqs,ok.bounded,same.valid,ok.fixed,fixed,
    ok.live.turn same.toSwapped,ok.pins.exchange same.toSwapped same.low same.high,
    ?_,ok.indexed.flip ok.ready same⟩
  change Spine.Labelled a.main v.markers (publicAt v.source.addr)
  intro q m
  rw [same.high]
  obtain ⟨e,rfl⟩ := Spine.crossing_point m
  exact ok.seen _ (Spine.crossed_second ok.ready e)

inductive Turn (I : Inputs) (d : Bool) :
    {X : Finset Point} → Model I d X → Model I (!d) (I.side d).toFinset → ℕ → Prop where
  | roots (v : Model I d (I.side (!d)).toFinset) (a : Archive v.other v.table v.K v.G)
      (same : Exchange.Reoriented v.arc.main v.arc.rev a.main a.rev) :
      Turn I d v
        ⟨v.source,v.other,v.table,v.K,v.G,a,v.fixed,v.moving,
         v.links,v.pins.exchange,v.markers,v.cache.turn⟩ 16

variable {z : Model I (!d) (I.side d).toFinset} {elapsed : ℕ}

theorem Turn.correct (run : Turn I d w z elapsed) (ok : w.Valid) :
    z.Valid ∧ z.source=w.source ∧ z.links=w.links ∧ z.markers=w.markers ∧
      z.loc=w.loc ∧ (∀csp,z.phi csp≤w.phi csp) ∧ elapsed=16 := by
  cases run with
  | roots v a same => exact ⟨flip_valid ok same,rfl,rfl,rfl,rfl,flip_phi ok same,rfl⟩

theorem Valid.turn (ok : w.Valid) : ∃z elapsed,Turn I d w z elapsed := by
  have src := ok.fixedSet
  subst X
  obtain ⟨l,r,m,b,sw⟩ := ok.ready.turn
  exact ⟨_,_,.roots w ⟨l,r,m,b⟩ sw⟩

end Model

end Direct

end DCH.Merger.Physical.PaperReplace
