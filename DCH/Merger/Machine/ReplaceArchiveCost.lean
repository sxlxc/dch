module

public import DCH.Merger.InitialProgram
public import DCH.Merger.Machine.ReplaceStartingPotential

/-! The same potential is used at allocation and at return.
The full publication, station and reclamation scales are included. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Exchange Seeding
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

def phi (s : Sites tab a b) (r : Opposite (K:=K) other s.bands) (csp : ℕ) :=
  let z := reserve (I:=I) (d:=d) s r csp
  let u := paired (I:=I) (d:=d) s r csp
  5*(8*(8*(105*u)+stationScale*(214*z)))+214*z

def rate (csp : ℕ) :=
  5*(8*(8*(105*pairedRate csp)+stationScale*(214*archival csp)))+214*archival csp

private theorem scaled {x m n : ℕ} (k : ℕ) (le : x≤m*n) : k*x≤(k*m)*n := by
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left k le

private theorem plus {x y l h n : ℕ} (one : x≤l*n) (two : y≤h*n) : x+y≤(l+h)*n := by
  rw [Nat.add_mul]
  exact Nat.add_le_add one two

theorem cost (ok : Exchange.Ready s r) (csp : ℕ) :
    phi (I:=I) (d:=d) s r csp≤rate csp*(N) := by
  have arc := scaled 214 (reserve_bound (I:=I) (d:=d) ok csp)
  have tab := scaled 8 (scaled 105 (paired_bound (I:=I) (d:=d) ok csp))
  exact plus (scaled 5 (scaled 8 (plus tab (scaled stationScale arc)))) arc

theorem depot {w : Reclaim.Depot I d (I.side (!d)).toFinset} (csp : ℕ) :
    w.phi csp=phi (I:=I) (d:=d) w.cabinet.arc.forward w.cabinet.arc.reverse csp := rfl

theorem depot_bound {X : Finset Point} {w : Reclaim.Depot I d X}
    (valid : w.Valid) (ok : Reclaim.reversible w.cabinet) (csp : ℕ) :
    w.phi csp≤rate csp*(N) := by
  have same := valid.valid.source
  subst X
  rw [depot]
  exact cost (I:=I) (d:=d) (Reclaim.exchange_ready valid.valid ok) csp

end Startup

end DCH.Merger.Physical.PaperReplace
