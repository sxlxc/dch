module

public import DCH.Merger.Machine.ReplaceDirectBuild

import Mathlib.Tactic

/-! Both creation and the subsequent replacement calls use the same state representation, public locators, potential and resident-space measure. -/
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

open Startup.Source Startup.Install
open Startup.Catalog
variable {legal : I.Legal} {lay : Layout} {res : Startup.Source.Result}
  {arc : Startup.Archive I d legal} {addr : Tagged → ℕ}
  {cs : List Layout.Crossing} {rs : List Startup.Catalog.Record}
  {g : ReversePatch.Links.Store} {book : Spine.PinTables} {ids : Spine.Markers} {cache : Spine.Cache}
  {ticks : ℕ}
local notation "publicHeap_" => Prod.fst (TimeM.ret (Startup.Archive.bridges arc lay res))
local notation "crossed_" => Prod.snd (TimeM.ret (Startup.Archive.bridges arc lay res))
local notation "forward_" => Seeding.Prepared.front (Startup.Archive.view arc)
local notation "back_" => Seeding.Prepared.back (Startup.Archive.view arc)
local notation "size_" => I.left.length+I.right.length

open Exchange Seeding
variable {b : Builder I d} {ans : CallResult (Active I)}

def assembleRate := Startup.Archive.initialRate 125+12000
def createRate (csp : ℕ) := assembleRate+endowment csp
def createPeak := 134+16*assembleRate

theorem Builder.Checked.valid (ok : b.Checked) : b.model.Valid := by
  have origin := ok.source.installed
  have cap : b.heap.keys.card≤footprintBound I := by
    have size := ok.source.space
    unfold heap footprintBound
    omega
  exact ⟨rfl,ok.linked,origin.clear.empty origin.primary,cap,b.arc.view.initial,
    ⟨ok.one.guard,ok.one.fields,ok.one.index⟩,⟨ok.two.guard,ok.two.fields,ok.two.index⟩,
    ok.live,ok.anchored,ok.marked,ok.index⟩

theorem Builder.Checked.cost (ok : b.Checked) : b.time≤assembleRate*(1+I.left.length+I.right.length) := by
  obtain ⟨t,mount,small⟩ := ok.mounted
  have walk := mount.paid ok.initial.space (source_count I d)
  have marks := ok.indexed
  have lanes := ok.lanes
  have rows : b.labels.time=6*I.eventSet.card+1 := by
    rw [labels,(crossing_rows _).2,(records ok.source.contacts).2]
  have limit := event_count I
  have main := Startup.Archive.account ok.initial ok.source 125
  unfold time assembleRate
  rw [Nat.add_mul]
  omega

inductive Create (I : Inputs) (d : Bool) : CallResult (Active I) → Prop where
  | run (b : Builder I d) (exec : b.Runs) (stored : b.Checked) : Create I d b.result

structure Created (I : Inputs) (ans : CallResult (Active I)) : Prop where
  valid : ans.state.Valid
  read : ans.state.locators.Valid I
  output : ans.output=I.visible.map ans.state.loc
  cost : ∀csp,ans.time+ans.state.phi csp≤createRate csp*(1+I.left.length+I.right.length)
  peak : ans.peak≤createPeak*(1+I.left.length+I.right.length)
  live : ans.state.size≤128*(1+I.left.length+I.right.length)

theorem Create.correct (run : Create I d ans) : Created I ans := by
  cases run with
  | run b _ ok =>
    have valid := ok.valid
    have used := valid.size
    have bound := ok.cost
    refine ⟨valid,valid.locators,ok.source.source.handles,?_,?_,used⟩
    · intro csp
      have extra := (valid.funds csp).trans (Nat.mul_le_mul_left (endowment csp)
        (show I.left.length+I.right.length≤1+I.left.length+I.right.length by omega))
      rw [createRate,Nat.add_mul]
      exact Nat.add_le_add bound extra
    · have main := ok.source.source.peak
      change b.res.peak+b.model.size+16*b.time≤createPeak*(1+I.left.length+I.right.length)
      rw [createPeak,Nat.add_mul,Nat.mul_assoc]
      omega

variable (d) in
theorem create (legal : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I)
    (crossed : Crossed S V) : ∃ans,Create I d ans := by
  obtain ⟨b,exec,stored⟩ := Builder.build d legal gp ex crossed
  exact ⟨b.result,.run b exec stored⟩

end Direct

end DCH.Merger.Physical.PaperReplace
