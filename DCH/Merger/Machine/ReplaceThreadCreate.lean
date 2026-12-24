module

public import DCH.Merger.Machine.ReplaceThreadReplace
public import DCH.Merger.Machine.ReplaceLostInstall
public import DCH.Merger.SearchSpineInstall

/-! Create the interleaved search list in a single pass over each of the ordered streams from the initial certificate. The caller pays for allocation and funds both the insert and release credits. -/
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


open Reclaim
namespace Threaded

variable {reuse : Point→Option ℕ} {csp handle : ℕ}
variable {g h : ReversePatch.Links.Store} {time : ℕ}

variable {X : Finset Point} {f : Cabinet I d X} {f₀ : Cabinet I d (I.side (!d)).toFinset}
  {tr : Cabinet.Trace f₀ p L} {silent : Cabinet.BlankTrace f₀ p L lo hi}

variable {Y : Inputs} {w : Depot I d X} {b : CallResult (Depot Y d X)}
  {index : FieldsAt} {lost : List Row} {issued : List Bundle}


open Startup Seeding Startup.Install
namespace Model
abbrev Initial (I : Inputs) (d : Bool) := Model I d (I.side (!d)).toFinset
local notation "N" => I.left.length+I.right.length
variable {ret : CallResult (Startup.Initial I d)}

variable {g₀ : ReversePatch.Links.Store} {ticks : ℕ} {book : Spine.PinTables}

def mounted (ret : CallResult (Depot I d X)) (g : ReversePatch.Links.Store)
    (pins : Spine.PinTables) (ids : Spine.Markers) (cache : Spine.Cache) (t : ℕ) :
    CallResult (Model I d X) :=
  ⟨⟨ret.state,g,pins,ids,cache⟩,ret.output,ret.time+t,ret.peak+t⟩

def createFee (csp : ℕ) := 9000*(Startup.Build.rate csp+8892+41+22368*(214*Startup.archival csp))+3000

def Create (I : Inputs) (d : Bool) (r : CallResult (Initial I d)) :=
  ∃b : Startup.Build I d,∃g pins ids cache t cost, b.Runs ∧
    Spine.LoadTables b.result.state.cabinet.arc.forward b.result.state.cabinet.arc.reverse
      (clipped b.stage.arc.plan.left) (clipped b.stage.arc.plan.right) g pins t ∧
    Catalog.Initialize d g b.stage.tabs.heap b.stage.records
      (Spine.rows b.result.state.cabinet.arc.forward).ret
      (ReversePatch.packet (Spine.hook b.result.state.cabinet.arc.reverse.blocks).ret).ret ids cache cost ∧
    r=mounted b.result g pins ids cache (t+cost)

structure Created (I : Inputs) (d : Bool) (r : CallResult (Initial I d)) : Prop where
  valid : r.state.Valid
  read : r.state.loc.Valid I
  output : r.output=I.visible.map r.state.loc.locate
  cost : ∀csp,r.time+r.state.phi csp≤createFee csp*(1+I.left.length+I.right.length)
  peak : ∀csp,r.peak≤createFee csp*(1+I.left.length+I.right.length)
  live : r.state.size≤96*(1+I.left.length+I.right.length)

theorem create_paid (ok : Startup.Created I d ret)
    (load : Spine.Mount ret.state.cabinet.arc.forward ret.state.cabinet.arc.reverse g₀ ticks)
    {time : ℕ} (fields_ : time≤ticks+600*(N)+12) (book : Spine.PinTables)
    {cost : ℕ} (charge : cost≤2124*(N)+120) (ids : Spine.Markers) (cache : Spine.Cache) (csp : ℕ) :
    (mounted ret g₀ book ids cache (time+cost)).time+(mounted ret g₀ book ids cache (time+cost)).state.phi csp≤createFee csp*(1+I.left.length+I.right.length) ∧
    (mounted ret g₀ book ids cache (time+cost)).peak≤createFee csp*(1+I.left.length+I.right.length) := by
  have bill : ticks+ret.state.cabinet.arc.threadCredit≤8892*(N)+41 :=
    load.paid ok.volume (source_count I d)
  have extra : ret.state.cabinet.arc.reserve csp≤Startup.archival csp*(N) :=
    Startup.reserve_bound (I:=I) (d:=d) (exchange_ready ok.valid.valid ok.boundaries) csp
  have prior := ok.paid csp
  have used := ok.peak csp
  have saved := Nat.mul_le_mul_left (Startup.archival csp)
    (show (N)≤1+I.left.length+I.right.length by omega)
  simp only [mounted,Model.phi,credit,createFee,Nat.add_mul,Nat.mul_assoc]
  omega

variable (d) in
theorem create (legal : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I)
    (crossed : Crossed S V) :
    ∃r : CallResult (Initial I d),Create I d r ∧ Created I d r := by
  obtain ⟨b,run,init⟩ := Startup.Build.create d legal gp ex crossed
  have ok := Startup.Build.post run init gp ex
  have len₁ := clip_size run.1.geometric.first (b.stage.legal.side_canonical d)
  have len₂ := clip_size run.1.geometric.second (b.stage.legal.side_canonical (!d))
  have sum : (I.side d).length+(I.side (!d)).length=N := by
    cases d
    · rfl
    · exact Nat.add_comm _ _
  have sizes := (Nat.add_le_add len₁ len₂).trans_eq sum
  obtain ⟨g,pins,time,loaded,live,fields_,ticks,load,price⟩ := Spine.mount_fields
    b.result.state.cabinet.arc.forward b.result.state.cabinet.arc.reverse ok.boundaries
      ok.volume sizes init.1.initial.correct.first.clipped init.1.initial.correct.second.clipped
  obtain ⟨ids,cache,cost,filled,labels,cached,charge⟩ :=
    init.1.table.initialize init.1.covers live (exchange_ready ok.valid.valid ok.boundaries) ok.volume
  have valid : (mounted b.result g pins ids cache (time+cost)).state.Valid :=
    ⟨ok.valid,ok.boundaries,live,fields_,labels,cached⟩
  exact ⟨mounted b.result g pins ids cache (time+cost),⟨b,g,pins,ids,cache,time,cost,run,loaded,filled,rfl⟩,
    valid,ok.read,ok.output,
    fun c => (create_paid ok load price pins charge ids cache c).1,fun c => (create_paid ok load price pins charge ids cache c).2,
    valid.live gp ex⟩

end Model

end Threaded

end DCH.Merger.Physical.PaperReplace
