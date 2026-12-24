module
public import DCH.Unified.Merger.TwoPhaseEngine.HandoffStart
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical
open GuardWindowBridge Schedule DisjointCoreBack DisjointCoreTwoPhase.Engine
open Fusion TaggedLane MergerCharges

variable {r : ℕ} {I J : Inputs} {K G : Finset Point} {b flip : Bool}
  {p : Point} {xs : List Point} {f : Heap}

variable {s : State} {frame : Heap} {limit : ℕ} {scan : StageSource r I J K G b flip p xs f}

/-- The price of the second pass includes the reserve that it creates.
The cleanup releases all retired rows and compacts the event stream. -/
theorem HandoffData.finish (d : HandoffData s scan frame limit)
    (change : PerturbedEdit I K b p xs J G flip) (legal : J.Legal) (zero : saved s (arg 9) = .nil)
    (empty : saved s (cell 31) = .nil) (src : (scan.data.lane b).map Loc.point = source J G b) :
    ∃ u a t out ys edit es k ops dead raw fresh phy pool entries rest,
      let events := Emit.collect raw []
      (phaseTwoRoutine b).Runs (Refine.packed s (Second.scratch fun _ => .nil))
        (Refine.packed u a) k limit ∧
      Publish.program.Runs u t (11 + finalCost d.zs.reverse edit dead raw) u.size ∧
      Publish.Published t out d.divHeap frame d.zs.reverse edit fresh events phy pool entries I J K G xs ∧
      (∃ op : Opposite (K:=d.L) d.tab (ArchiveWindow.interiorBands d.raw), ∃ tape retired,
        Second.Woven d.τ (discretize ((painted d.τ J G).side (!b)).toFinset d.L)
          op d.zs.reverse edit fresh ∧
        Publish.Ready u rest d.divHeap frame I J K G op d.zs.reverse edit fresh dead phy tape retired
          pool entries raw ∧ dead.keys.card ≤ 5*retired.length) ∧
      t.size + raw.length + dead.keys.card = u.size + events.length ∧
      Publish.order u = Second.Direction.first (ArchiveWindow.interiorBands d.raw) (Second.Direction.bit s) ∧
      Follows (Publish.order u) fresh ∧ ClosedFeed rest u edit ∧
      d.blocks.Forall₂ (CandidateModels (!b) d.τ) ys ∧
      Refine.Forest d.windows d.τ (Second.jobs d.blocks ys) edit es ∧
      Second.Segments d.τ (discretize ((painted d.τ J G).side (!b)).toFinset d.L) d.blocks edit ∧
      edit.length = d.blocks.length + es.length ∧
      TreeBill.Trace (archiveReserve ys) (archiveReserve edit) ops ∧
      (∀ op ∈ ops, op.2 = Refine.opFee) ∧ ops.length = d.blocks.length + 2*es.length ∧
      (∃ build ≤ k, build + archiveReserve ys ≤ Second.setup d.raw.length ys ∧
        k - build ≤ (ops.map Prod.fst).sum + Refine.fixedCost*ops.length + C_slice*d.fuel + 2) ∧
      k + archiveReserve ys ≤ (ops.map Prod.fst).sum + Refine.fixedCost*ops.length +
        C_slice*d.fuel + Second.setup d.raw.length ys + 2 := by
  obtain ⟨dead,phy,tape,retired,pool,entries,raw,deb,region⟩ := d.cleanup
  obtain ⟨rest,rows,u,a,ys,edit,es,k,ops,run,_,dir,kept,retained,closed,models,forest,tiles,count,trace,fees,len,setup,pay⟩ :=
    phaseTwoFramed_runs (W:=d.windows) (limit:=limit) (fuel:=d.fuel)
      (fun rest => Region rest (dead ∪ (Emit.eventHeap raw ∪ (d.divHeap ∪ frame))) (d.zs.reverse.flatMap SiteData.ids))
      (d.history.chains b).order d.stack zero empty legal d.tag src (fun _ => .nil) rfl (d.initialize _ region)
  have room := (d.slab.source_size d.recorded.packet d.stack models).2
  have limit' := d.room
  rw [max_eq_right (show s.size + capacity ys + C_col_space*(1+Second.width ys.reverse) ≤ limit by omega)] at run
  obtain ⟨op,fresh,woven,flow⟩ := Second.stack_weave d.stack d.slab.geometry.cuts d.headers d.slab.turns tiles
  obtain ⟨g,part,keys⟩ := rows.split
  obtain ⟨links,clean⟩ := retained.restore _ _ part keys
  have ret : Publish.Retained u rest (dead ∪ (Emit.eventHeap raw ∪ (d.divHeap ∪ frame))) d.zs.reverse :=
    ⟨retained.head,links,rows.unique,g,part,keys,clean⟩
  have side : Publish.order u = Second.Direction.first (ArchiveWindow.interiorBands d.raw)
      (Second.Direction.bit s) := by rw [Publish.order,closed.empty];exact dir
  have ready : Publish.Ready u rest d.divHeap frame I J K G op d.zs.reverse edit fresh dead phy tape retired
      pool entries raw := ⟨ret,deb.transfer kept,woven.1,by rw [side];exact flow _⟩
  obtain ⟨t,out,last,post,small,size⟩ := ready.publish change closed
  exact ⟨u,a,t,out,ys,edit,es,k,ops,dead,raw,fresh,phy,pool,entries,rest,run,last,post,
    ⟨op,tape,retired,woven,ready,small⟩,size,side,
    ready.follows,closed,models,forest,tiles,count,trace,fees,len,setup,pay⟩

end DCH.Unified.Merger.TwoPhaseEngine
