module

public import DCH.Merger.ExchangeAnchors
public import DCH.Merger.Machine.ReplaceTurnStep

/-! Transport the exact Replace potential to the other input. The paired
terms are symmetric and increasing in the credit of the newly active
searches. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
variable {x : Opened s u p L} {r : RepairTrace x} {csp handle : ℕ}

variable {X : Finset Point}


open Exchange (Braced)
namespace Reclaim
variable {f : Cabinet I d X} {f₀ : Cabinet I d (I.side (!d)).toFinset}
  {index : FieldsAt} {tr : Cabinet.Trace f₀ p L} {silent : Cabinet.BlankTrace f₀ p L lo hi}
  {lost : List Row} {issued : List Bundle}

variable {w : Depot I d X} {Y : Inputs} {out : CallResult (Cabinet Y d X)}

open Exchange (Reoriented)

private theorem paired_mono (I : Inputs) (d : Bool) (a b : Finset Point) {i j : ℕ} (n csp : ℕ)
    (less : i≤j) : pairedPotential I d a b i n csp ≤ pairedPotential I d a b j n csp := by
  unfold pairedPotential forwardPotential dualPotential replacementPotential archivePotential
  gcongr

/-- A second interpretation of the two stored streams. The public
and private addresses are still in the same `Depot`. -/
structure Other (w : Depot I d X) where
  low : SiteEnd (I.side d).toFinset X w.cabinet.K
  high : SiteEnd (I.side d).toFinset X w.cabinet.K
  forward : Sites w.cabinet.other low high
  reverse : Opposite (K:=w.cabinet.arc.G) w.cabinet.table forward.bands

namespace Other

def Resident (v : Other w) :=
  Reoriented w.cabinet.arc.forward w.cabinet.arc.reverse v.forward v.reverse

def reserve (v : Other w) (csp : ℕ) :=
  archivePotential V X v.forward.selected (v.reverse.selections.image PointCertificate.origin)
    v.forward.energy v.reverse.energy csp

def paired (v : Other w) (csp : ℕ) :=
  pairedPotential I (!d) v.forward.selected (v.reverse.selections.image PointCertificate.origin)
    v.forward.energy v.reverse.energy csp

def phi (v : Other w) (csp : ℕ) :=
  5*(8*(8*(105*v.paired csp)+stationScale*(214*v.reserve csp)))+214*v.reserve csp

theorem cost {v : Other w} (valid : w.Valid) (ok : reversible w.cabinet) (same : v.Resident) (csp : ℕ) :
    v.phi csp≤w.phi csp := by
  have prior := exchange_ready valid.valid ok
  unfold Resident at same
  have reserve_ : v.reserve csp≤w.cabinet.arc.reserve csp := same.paid prior csp
  obtain ⟨a,b,left,right⟩ := same.account prior
  have paired_ : v.paired csp≤w.cabinet.arc.paired I d csp := by
    unfold paired IndexedArchive.paired
    rw [a,b,right,pairedPotential_swap I d]
    exact paired_mono _ _ _ _ _ _ left
  change 5*(8*(8*(105*v.paired csp)+stationScale*(214*v.reserve csp)))+214*v.reserve csp ≤
    5*(8*(8*(105*w.cabinet.arc.paired I d csp)+stationScale*(214*w.cabinet.arc.reserve csp)))+
      214*w.cabinet.arc.reserve csp
  gcongr

theorem space {v : Other w} (valid : w.Valid) (same : v.Resident) :
    ArchiveSpace.volume v.forward v.reverse≤12*(I.left.length+I.right.length) := by
  unfold Resident at same
  have size := (same.valid.space 125).1
  have count : (I.side d).toFinset.card+X.card≤I.left.length+I.right.length := by
    rw [valid.valid.source,Nat.add_comm]
    exact source_count I d
  exact size.trans (Nat.mul_le_mul_left _ count)

end Other

theorem Depot.Valid.other (valid : w.Valid) (ok : reversible w.cabinet) :
    ∃v : Other w, v.Resident ∧ ArchiveSpace.volume v.forward v.reverse≤12*(I.left.length+I.right.length) ∧
      ∀csp,v.phi csp≤w.phi csp := by
  obtain ⟨a,b,fw,bw,same⟩ := (exchange_ready valid.valid ok).turn
  let v : Other w := ⟨a,b,fw,bw⟩
  have resident : v.Resident := same
  exact ⟨v,resident,Other.space valid resident,Other.cost valid ok resident⟩

end Reclaim

end DCH.Merger.Physical.PaperReplace
