module

public import DCH.Merger.InitialProgram
public import DCH.Merger.Machine.ReplaceStartReturn

/-! The containment test is a predicate on the two input chains.
Any two crossings enclosing the two neighbors suffice. No information
about the chosen shortcuts or stored boundary handles enters the test. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Exchange Seeding Cslib.Algorithms.Lean
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

namespace Startup

variable {G K : Finset Shortcut} {tab : CandidateTable (I.side (!d)).toFinset}
  {other : CandidateTable (I.side d).toFinset}
  {a b : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G}
  {s : Sites tab a b} {r : Opposite (K:=K) other s.bands}
local notation "N" => I.left.length+I.right.length

open Source

def Inside (I : Inputs) (d : Bool) (p : Point) (L : List Point) :=
  p∉L → ∃lo hi : Point, (∃pre tail,I.side d=pre++p::tail ∧ pre.getLast?=some lo ∧ tail.head?=some hi) ∧
    ∃e f : EdgeEquality (I.side (!d)).toFinset (I.side d).toFinset ∅,
      e.point.1≤lo.1 ∧ hi.1≤f.point.1

variable {X : Finset Point} {w : Reclaim.Depot I d X}

theorem inRange (ok : w.Valid) (both : Reclaim.reversible w.cabinet)
    (inside : Inside I d p L) : w.cabinet.InRange p L := by
  have same := ok.valid.source
  subst X
  intro gone
  obtain ⟨lo,hi,near,e,f,low,high⟩ := inside gone
  obtain ⟨l,r,_,_,first,last,h,front,_⟩ := both
  refine ⟨lo,hi,near,?_⟩
  rw [first,last] at front ⊢
  exact ⟨(front (Seeding.install e h.front)).1.trans low,high.trans (front (Seeding.install f h.front)).2⟩

theorem crossed (ok : w.Valid) (both : Reclaim.reversible w.cabinet) : Crossed S V := by
  have same := ok.valid.source
  subst X
  obtain ⟨_,_,_,_,first,last,h,front,back⟩ := both
  rw [first,last] at front back
  exact Seeding.toCrossed h front back

theorem replace (ok : w.Valid) (both : Reclaim.reversible w.cabinet)
    (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (inside : Inside I d p L) :
    ∃ret : CallResult (Reclaim.Depot (J) d X),Reclaim.Run w (w.loc.locate p) L (fun _ => none) 125 ret ∧
      Reclaim.BothViews w L 125 ret ∧
      ret.peak≤(22+Reclaim.extraPeak 125)*(1+I.left.length+I.right.length+L.length) := by
  obtain ⟨ret,exec,post⟩ := ok.replace_both (reuse:=fun _ => none) both legal gp gp' ex ex'
    (inRange ok both inside) (fun _ _ _ impossible => nomatch impossible) (le_refl 125)
  exact ⟨ret,exec,post,post.toReturn.linear ok gp ex⟩

end Startup

end DCH.Merger.Physical.PaperReplace
