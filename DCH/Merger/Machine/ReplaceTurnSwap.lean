module

public import DCH.Merger.Machine.ReplaceTurnPanel

/-! Activate the opposite certificate view. Only the two descriptor pointers change roles. The theorem keeps both addresses and the potential inequality for the subsequent directory installation. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean ClipAccess
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

namespace Switch
variable {h : Storage} {root : ℕ} {xs : List Cell} {u w : Cell}

open Startup Startup.Source
open Reclaim (Keeps)
variable {u : Layout} {q : Point} {c : Cell} {i j : ℕ}
local notation "N" => I.left.length+I.right.length

open Reclaim
def active (w₀ : Depot I d S) (v : Other w₀) : Panel I (!d) := by
  cases d <;>
    exact ⟨layout w₀.cabinet.image,w₀.cabinet.image.heap,w₀.cabinet.other,w₀.cabinet.table,
      w₀.cabinet.K,w₀.cabinet.arc.G,v.low,v.high,v.forward,v.reverse,
      ⟨w₀.cabinet.store,w₀.cabinet.fixed,w₀.cabinet.ports⟩,
      ⟨⟨w₀.cabinet.arc.ranges,w₀.cabinet.arc.edge⟩,w₀.cabinet.tags,w₀.cabinet.front⟩⟩

variable {X : Finset Point} {old : Depot I d X}
  {w₀ : Depot I d (I.side (!d)).toFinset}
  {a : Panel I d}

theorem active_valid {v : Other w₀} (ok : w₀.Valid) (same : v.Resident) :
    (active w₀ v).Valid := by
  have paired := ok.valid.shelled.stationed.ported
  have main := paired.tapes.base.main
  have fixed : Lane.Valid
      ⟨⟨w₀.cabinet.arc.ranges,w₀.cabinet.arc.edge⟩,w₀.cabinet.tags,w₀.cabinet.front⟩
      (cells d w₀.cabinet.image.A w₀.cabinet.image.B) V w₀.cabinet.arc.G :=
    ⟨⟨main.active,main.index,main.links⟩,paired.tapes.forward,ok.valid.shelled.index⟩
  have moving : Lane.Valid ⟨w₀.cabinet.store,w₀.cabinet.fixed,w₀.cabinet.ports⟩
      (cells (!d) w₀.cabinet.image.A w₀.cabinet.image.B) S w₀.cabinet.K :=
    ⟨paired.tapes.base.back,paired.tapes.reverse,paired.index⟩
  have source := sources main.housed.links
  cases d <;> exact ⟨source,same.valid,moving,fixed⟩

/-- A record view of precisely the held cells of the old archive,
in the order they occupy on the opposite side. -/
inductive Activate (I : Inputs) (d : Bool) : {X : Finset Point} → Depot I d X → Panel I (!d) → Prop
  | turn (w : Depot I d (I.side (!d)).toFinset) (v : Other w) (stored : v.Resident) :
    Activate I d w (active w v)

structure Activated (old : Depot I d X) (next : Panel I (!d)) : Prop where
  valid : next.Valid
  shared : next.base=layout old.cabinet.image ∧ next.heap=old.cabinet.image.heap
  locators : next.loc=old.loc.locate
  paid : ∀csp,next.phi csp≤old.phi csp

theorem activate (ok : old.Valid) (ready : reversible old.cabinet) :
    ∃next : Panel I (!d),Activate I d old next ∧ Activated old next := by
  have eq := ok.valid.source
  subst X
  obtain ⟨v,stored,_,cost⟩ := ok.other ready
  refine ⟨active old v,.turn old v stored,active_valid ok stored,?_,?_,?_⟩
  · cases d <;> exact ⟨rfl,rfl⟩
  · cases d <;> rfl
  · cases d <;> exact cost

end Switch

end DCH.Merger.Physical.PaperReplace
