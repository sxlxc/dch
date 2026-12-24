module

public import DCH.Merger.Machine.ScanPivotImmutable
import Mathlib.Tactic

/-! Initialize both splitter indices from the same merger construction. Activating the opposite stream preserves the freshly seeded states and needs no second scan of the archive. -/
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


open EqualityIndex.Pivot.Shared.Incremental


private theorem index_of_queue {X : Finset Point} {w : Model I d X} {n : ℕ} (ok : w.Valid)
    (queue : SeedQueue w.table (Exchange.inside w.arc.main) n)
    (cost : n≤202*(1+I.left.length+I.right.length)) :
    ∃time after,w.BuildIndex time after ∧ w.Indexed after ∧
      time+after≤1212123*(1+I.left.length+I.right.length) := by
  obtain ⟨k,m,init_,ready,fee⟩ := provision w.loc queue
  refine ⟨_,m,⟨_,k,ok.names,init_,rfl⟩,ready,?_⟩
  have card := ok.table_length
  have bound := ok.volume
  unfold ArchiveSpace.volume at bound
  omega

theorem Builder.alternate (exec : b.Runs) (ok : b.Checked) :
    ∃z time after,Model.Turn I d b.model z 16 ∧ z.BuildIndex time after ∧ z.Indexed after ∧
      time+after≤1212123*(1+I.left.length+I.right.length) := by
  obtain ⟨l,r,m,u,sw⟩ := ok.valid.ready.turn
  let a : Archive b.model.other b.model.table b.model.K b.model.G := ⟨l,r,m,u⟩
  let z : Model I (!d) V :=
    ⟨b.model.source,b.model.other,b.model.table,b.model.K,b.model.G,a,b.model.fixed,b.model.moving,
     b.model.links,b.model.pins.exchange,b.model.markers,b.model.cache.turn⟩
  have run : Model.Turn I d b.model z 16 := .roots b.model a sw
  have valid := (run.correct ok.valid).1
  have call := exec.geometric.second.traces
  obtain ⟨n,queue,charge⟩ := boot_queue call
  have slots : inside z.arc.main=Seeding.records b.arc.plan.right.pieces := by
    change inside m=_
    rw [sw.forward]
    change (outside b.arc.view.back).map Record.active=_
    rw [b.arc.view.held,call.original]
  rw [←slots] at queue
  have count : 1+(I.side d).length+(I.side (!d)).length=1+I.left.length+I.right.length := by
    cases d
    · rfl
    · change 1+I.right.length+I.left.length=_
      omega
  have budget := ok.initial.correct.second.cost
  rw [count] at budget
  unfold Seeding.Directional.work at budget
  obtain ⟨i,j,build,ready,paid⟩ := index_of_queue valid queue (by omega)
  exact ⟨z,i,j,run,build,ready,paid⟩

end Direct
end DCH.Merger.Physical.PaperReplace
