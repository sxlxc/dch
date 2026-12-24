module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MarginView
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MarginRotate
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RecordPlan
public import DCH.Unified.Merger.PhysMergerFinal.Finish.NormalIndex
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenHitLog
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

variable {first : First a target elapsed τ}

namespace Margin
open Block Retiring
open CrossingWire (Item WireStore wireArgs wireCrossingsRoutine)
variable {r : Block.Frame (3+N)} (q : Routed r y events div initial final s a elapsed work)
  (sc : Scope job)
  (sp : Split sc.recorded.heap sc.ext
    (archive ∪ (div ∪ (CrossingWire.eventHeap (emitted events) ∪ f))))
  (sep : archive.Disjoint (div ∪ (CrossingWire.eventHeap (emitted events) ∪ f)))
include q sp sep

theorem carrier :
    Carrier ⟨y.reg,sc.recorded.heap⟩ events div archive sc.ext f := by
  have batch := q.selected.batch
  have old := batch.scrub.before
  have ed := (rows_disjoint_union_right.mp batch.input.dividersSeparate).1
  have ef := (rows_disjoint_union_right.mp (rows_disjoint_union_right.mp old.separate).2).2
  have df := (rows_disjoint_union_right.mp (rows_disjoint_union_right.mp old.boxes).2).2
  obtain ⟨newHeap,rest,blocks,_⟩ := rotate_back (sp.swap sep).1 (sp.swap sep).2
    (rows_disjoint_union_right.mpr ⟨ed,df⟩) ef
  exact ⟨newHeap.eq,rest,(rows_disjoint_union_right.mp newHeap.sep).2,blocks,old.head,old.nil⟩

theorem rebuilt (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (search : Bridge.Searches job events div) :
    ∃ wire post boxes ps jobs,
      WiredBatch q.selected.low q.selected.high y events div archive
        ⟨q.selected.t.reg,sc.recorded.heap⟩ sc.ext wire post boxes ps jobs
        (sc.basis actual edit q.selected.archive) := by
  have ch := q.selected.choice
  have empty (d : Bool) : toRetire b d q.selected.ls q.selected.rs = [] := by
    simp [toRetire,Tip.picked,ch.lo.nil,ch.hi.nil]
  let bg := sc.basis actual edit q.selected.archive
  let t : Store (16+16) 10 := ⟨q.selected.t.reg,sc.recorded.heap⟩
  have after_ := carrier q sc sp sep
  have before := q.selected.batch
  have p := q.pass
  have ok : Scrubbed q.selected.low q.selected.high y events div archive t sc.ext bg :=
    ⟨before.scrub.before,nofun,bg.idle actual edit (ch.west_.idle (empty false))
      (ch.east_.idle (empty true)),after_,nofun⟩
  obtain ⟨wire,d,c,ps,run,output,marks⟩ := Ticket.wire_runs_of_lane p.taken.shelf
    after_.separate after_.boxes ok.lanes
  have shelf : ∀ᶠ τ in levels, ∃ p : First a (middle r) elapsed τ, Reverse.Shelf p s events div := by
    filter_upwards [q.selected.passages] with τ step
    obtain ⟨p,w,_⟩ := step
    exact ⟨p,w.taken.shelf⟩
  obtain ⟨jobs,order,owners⟩ := Ticket.published_jobs shelf (valid_events search.stream)
    search.located marks output.originals.1
  have eq : (wireStart events div archive sc.ext f).size = bg.capacity y.size t.size := by
    have shape : t.heap = (wireStart events div archive sc.ext f).heap := after_.eq
    exact congrArg Finset.card (congrArg Finmap.keys shape.symm)
  refine ⟨wire,d,c,ps,jobs,ok,?_,by rw [←eq];exact run,
    output,marks,order,owners,before.count⟩
  have dividers := (rows_disjoint_union_right.mp before.input.dividersSeparate).1
  refine ⟨after_.separate,rows_disjoint_union_right.mpr ⟨dividers,after_.boxes⟩,
    before.input.keys,before.input.unique,before.input.queue,?_⟩
  intro item m
  obtain ⟨q,good,rd,known⟩ := p.taken.shelf.supply
    (g:=job.ext) (fun _ _ rd => rd) item m
  exact ⟨q,known.move good ok.lanes,rd⟩

end Margin
end DCH.Unified.Merger.PhysMergerFinal.Finish
