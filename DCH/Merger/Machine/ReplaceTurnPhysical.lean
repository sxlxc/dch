module

public import DCH.Merger.Machine.ReplaceTurnDepot

/-! A physical change of editing direction including the cost of reinstalling the private directory. The two certificate streams and their credit are carried through intact up to activation. This reference switch still takes linear time. -/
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
variable {X : Finset Point} {old : Depot I d X}
  {w₀ : Depot I d (I.side (!d)).toFinset}
  {a : Panel I d}

open Panel (Directory)
variable {b : Panel I (!d)}

def distance (old : Depot I d X) {b : Panel I (!d)} (v : Directory b)
    (t : EdgeTape (UpperChain (I.side (!(!d))).toFinset) EdgeLabels) :
    CallResult (Initial I (!d)) :=
  let bill := 16+v.time+v.extra
  ⟨v.state t,[],bill,old.space+bill⟩

inductive Run (old : Depot I d X) : CallResult (Initial I (!d)) → Prop
  | swap {b : Panel I (!d)} (step : Activate I d old b) (v : Directory b)
      (write : v.Runs) {t : EdgeTape (UpperChain (I.side (!(!d))).toFinset) EdgeLabels}
      (cursor : AtSource v.heap (b.base.source (!(!d))) t) : Run old (distance old v t)

def rate := 3016+Panel.directoryRate

structure Switched (old : Depot I d X) (out : CallResult (Initial I (!d))) : Prop where
  valid : out.state.Valid
  ready : reversible out.state.cabinet
  locators : out.state.loc.Valid I
  same : out.state.loc.locate=old.loc.locate
  source : layout out.state.cabinet.image=layout old.cabinet.image
  empty : out.output=[]
  credit : ∀csp,out.state.phi csp≤old.phi csp
  work : out.time≤rate*(1+I.left.length+I.right.length)
  peak : out.peak≤(22+rate)*(1+I.left.length+I.right.length)
  live : out.state.space≤22*(1+I.left.length+I.right.length)
  volume : out.state.cabinet.arc.volume≤12*(I.left.length+I.right.length)
  directory : ∃(b : Panel I (!d)) (v : Directory b),∃t,Activate I d old b ∧
    v.Runs ∧ AtSource v.heap (b.base.source (!(!d))) t ∧ v.Valid ∧ out=distance old v t

theorem turn (ok : old.Valid) (ready : reversible old.cabinet)
    (gp : GeneralPosition I.points) (ex : exclusive I) :
    ∃out : CallResult (Initial I (!d)),Run old out ∧ Switched old out := by
  obtain ⟨b,step,act⟩ := activate ok ready
  obtain ⟨v,run,good⟩ := Directory.write act.valid gp ex
  obtain ⟨t,cursor,valid,post⟩ := good.installed gp ex
  have bill : 16+v.time+v.extra≤rate*(1+I.left.length+I.right.length) := by
    have top := good.duration
    have low := good.bound gp ex
    rw [rate,Nat.add_mul]
    omega
  have old_ := ok.fit.linear ok.valid gp ex
  obtain ⟨same,credit⟩ := v.same t
  exact ⟨distance old v t,.swap step v run cursor,
    ⟨valid,post,valid.valid.valid_locators,same.trans act.locators,act.shared.1,
    rfl,fun csp => (credit csp).trans_le (act.paid csp),bill,
    (Nat.add_le_add old_ bill).trans_eq (Nat.add_mul _ _ _).symm,
    valid.fit.linear valid.valid gp ex,act.valid.volume,b,v,t,step,run,cursor,good,rfl⟩⟩

end Switch

end DCH.Merger.Physical.PaperReplace
