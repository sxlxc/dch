module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.JoinSteps
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Rebuilt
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
open GuardWindow.Queue (Ticket)
structure Join (p : Plan) where
  qs : List Ticket
  rs : List SearchResult
  t : Store DisjointCoreBack.StageWidth 10
  log : Repair.Journal
  book : Indexing.Old.Journal
  runs : Repair.Stitched p rs log book t
  joined : Rebuilt p qs rs
  meter : Cost.Meter p (Repair.words log) qs rs

def Join.words {p : Plan} (a : Join p) := Repair.words a.log

theorem Join.build {p : Plan} {qs : List Ticket} {rs : List SearchResult}
    {u : Store (BridgeWidth+CutWidth) 10} {log : Repair.Journal} {v y : CutUndo.Scratch} {book : Indexing.Old.Journal}
    {l r : DisjointCoreBack.Segment}
    (go : Repair.Rebuild p rs log u)
    (meter : Cost.Meter p (Repair.words log) qs rs)
    (out : WithCuts p qs rs u.heap)
    (clear : CutUndo.scrub.Runs ⟨Repair.cuts log,u.heap⟩ v CutUndo.scrubCost u.size)
    (clean : Margin.purge.Runs ⟨Margin.payload book,v.heap⟩ y Margin.price v.size)
    (left : l.Ready y.heap) (right : r.Ready (l.result 4 y.heap))
    (eq : siteArgs l r = siteArgs p.west p.east)
    (c : l.fresh.length + r.fresh.length = p.count) :
    ∃ a : Join p, a.qs = qs ∧ a.rs = rs ∧ a.log = log ∧ a.book = book ∧ a.t.heap = siteHeap l r y.heap := by
  obtain ⟨t,run,done,_⟩ := spliceSitesCoreRoutine_runs left right
  rw [eq,c] at run
  exact ⟨⟨qs,rs,_,log,book,Repair.stitch (p:=p) (rs:=rs) go clear clean run,⟨_,out⟩,meter⟩,rfl,rfl,rfl,rfl,done⟩

theorem Join.of_stages {p : Plan} (stages : Stages p) :
    ∃ a : Join p, Joined p a.qs a.rs a.t.heap ∧ a.log = (fun _ => .nil) ∧
      a.book = fun _ => .nil := by
  obtain ⟨u',g,qs,rs,ids,go',done,ports,tracks,ins⟩ :=
    repairBridges_runs stages.queue stages.tracks stages.wire
  have w : Bridged p qs rs u'.heap := ⟨g,ids,done.reroute,ports,tracks,ins⟩
  obtain ⟨f,cut⟩ := stages.cuts _ _ _ w
  obtain ⟨t,next_,renewed⟩ := renewShortcutsCoreRoutine_runs cut.left cut.right
  obtain ⟨u,go,eq⟩ := Repair.restore_cut (p:=p) (rs:=rs) (log:=fun _ => .nil)
    (Cost.repairPatched_empty go') (funext fun i => Banks.right_reg u'.reg (fun _ : Fin 32 => .nil) u'.heap i) next_
  have out : WithCuts p qs rs u.heap := eq.symm ▸ (show WithCuts p qs rs t.heap from
    ⟨_,_,w,cut,renewed⟩)
  obtain ⟨l,r,left,right,eq,c⟩ := stages.sites _ _ _ out
  obtain ⟨v,clean,he⟩ := Margin.purge_none u.heap
  have sweep : Margin.purge.Runs ⟨Margin.payload (fun _ => .nil),u.heap⟩ v Margin.price u.size := by
    rw [Margin.payload_blank];exact clean
  obtain ⟨a,f,g,log,blank,heap⟩ := Join.build go (.inl rfl) out (CutUndo.idle u.heap) sweep
    (l:=l) (r:=r) (by rw [he];exact left) (by rw [he];exact right) eq c
  rw [he] at heap
  refine ⟨a,?_,log,blank⟩
  rw [f,g]
  exact ⟨_,_,_,out,left,right,eq,c,heap⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish
