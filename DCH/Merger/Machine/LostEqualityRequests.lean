module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.Machine.LostEqualityAttach

/-! Interpret a phase band's source pointers using its open interval.
Selections and the two saved bounds require no replies. The indices
used here describe the data supplied by the phase in the simulation. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open Cslib.Algorithms.Lean
open CertificateDifference (Proposal)
open scoped Classical

variable {S V T : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "Bnd" => SiteBand S T G
local notation "EdgeEq" => EdgeEquality S T G
local notation "End" => SiteEnd S T G

variable {α : Type} {a b : SiteEnd S T G}

def takeInside (lo hi : ℝ) (pick : Point→α) (q : Point) : Option α :=
  if lo<q.1 ∧ q.1<hi then some (pick q) else none

def requestAt (lo hi : ℝ) (pick : Point→α) (z : End) :=
  (crossingOf (ownerKey z)).bind (takeInside lo hi pick)

theorem requested (pick : Point→α) (ss : Sites table a b) (span : a.point.1<b.point.1) :
    ss.records.filterMap (requestAt a.point.1 b.point.1 pick)=(interior ss).map pick := by
  let f := takeInside a.point.1 b.point.1 pick
  have comp : ss.records.filterMap (requestAt a.point.1 b.point.1 pick)=ss.rightCrossings.filterMap f := by
    rw [Sites.rightCrossings,List.filterMap_filterMap]
    rfl
  have base : (interior ss).filterMap f=(interior ss).map pick := by
    suffices ∀xs : List Point,(∀q∈xs,q∈interior ss) → xs.filterMap f=xs.map pick from
      this _ (fun _ m => m)
    intro xs
    induction xs with
    | nil => exact fun _ => rfl
    | cons q qs ih =>
      intro sub
      have same : f q=some (pick q) := by
        have rng := interior_range (sub _ List.mem_cons_self)
        simp [f,takeInside,rng.1,rng.2]
      rw [List.filterMap_cons,same]
      exact congrArg (List.cons _) (ih (fun y h => sub y (.tail _ h)))
  rw [comp,interior_append ss span,List.filterMap_append,base]
  cases b <;> simp [ownerKey,crossingOf,f,takeInside,SiteEnd.point]

variable (owner : SiteKey→ℕ) (pub faces : Point→EndRow) (edges : Point→Proposal)
  (lo hi : ℝ)

def sourceRef (z : End) : PhaseRef :=
  match requestAt lo hi (fun q => shells (edges q)) z with
  | some src => .crossing src
  | none => .known (endPort owner pub faces z)

theorem source_saved {z : End} (outside : ¬(lo<z.point.1 ∧ z.point.1<hi)) :
    sourceRef owner pub faces edges lo hi z=.known (endPort owner pub faces z) := by
  cases z with
  | selected => rfl
  | equality g =>
    have neg : ¬(lo<g.point.1 ∧ g.point.1<hi) := outside
    simp [sourceRef,requestAt,ownerKey,crossingOf,takeInside,neg]

local notation "ref_" => sourceRef owner pub faces edges (Prod.fst (SiteEnd.point a)) (Prod.fst (SiteEnd.point b))

theorem source_requests (ss : Sites table a b) (span : a.point.1<b.point.1) :
    (scanRequests (ss.bands.map (packetBand ref_))).ret=(interior ss).map (fun q => shells (edges q)) := by
  rw [(scan_requests ref_ ss).1,←requested _ ss span]
  have eq : (fun z : End => (ref_ z).request)=requestAt a.point.1 b.point.1 (fun q => shells (edges q)) := by
    funext z
    unfold sourceRef
    cases requestAt a.point.1 b.point.1 (fun q => shells (edges q)) z <;> rfl
  rw [eq]

end DCH.Merger.Physical.PaperReplace.EqualityIndex
