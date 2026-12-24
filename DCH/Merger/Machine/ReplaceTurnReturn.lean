module

public import DCH.Merger.ExchangeAnchors
public import DCH.Merger.Machine.ReplaceTurnBudget

/-! The same Replace execution and its two certificate views. The work,
report, surviving handles and peak refer to the actual returned state.
The opposite view is identified by its complete ordered record streams. -/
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

/-- The archive can be read in either direction. The outer rows and
the guard directory continue to use the physical orientation of the call. -/
structure BothViews (w : Depot I d X) (L : List Point) (csp : ℕ) {Y : Inputs}
    (ret : CallResult (Depot Y d X)) : Prop extends Return w L csp ret where
  boundaries : reversible ret.state.cabinet
  certificate : Exchange.Ready ret.state.cabinet.arc.forward ret.state.cabinet.arc.reverse
  other : ∃v : Other ret.state, v.Resident ∧
    ArchiveSpace.volume v.forward v.reverse≤12*(Y.left.length+Y.right.length) ∧
    ret.time+v.phi csp≤w.phi csp+rate csp*(1+L.length+ret.output.length)

theorem Depot.Valid.replace_both (ok : w.Valid) (both : reversible w.cabinet)
    (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (range : w.cabinet.InRange p L)
    (policy : ∀q∈L,∀i,reuse q=some i → (basesOf w.cabinet.image.A w.cabinet.image.B).owns I q i)
    (large : 125≤csp) :
    ∃ret : CallResult (Depot (J) d X),
      Run w (w.loc.locate p) L reuse csp ret ∧ BothViews w L csp ret := by
  obtain ⟨ret,run,post⟩ := ok.replace_using legal gp gp' ex ex' range policy large
  have kept := run.preserve ok both legal range post.valid gp' ex'
  obtain ⟨v,relation,volume,credit⟩ := post.valid.other kept
  exact ⟨ret,run,post,kept,exchange_ready post.valid.valid kept,v,relation,volume,
    (Nat.add_le_add_left (credit csp) ret.time).trans post.work⟩

end Reclaim

end DCH.Merger.Physical.PaperReplace
