module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutSetup
public import DCH.Unified.Merger.PhysMergerFinal.Finish.JoinProof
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

open GuardWindow.Queue (Ticket)
variable {plan : Plan} {ls rs : Tip.Register}

def Prepared.Execution (plan : Plan) (words : Fin 32 → Word) :=
  ∃ t qs rs, Cost.repairPatched.Runs ((repairArgs plan.start plan.jobs).extend words) t
      (queueWork plan.events.length rs + 69 * plan.events.length + 2 + 2000)
      (plan.start.size+2*plan.events.length) ∧
    Bridged plan qs rs t.heap ∧ Cost.Meter plan words qs rs ∧ t.extra = words

theorem Prepared.rebuild_runs {log : Repair.Journal}
    (a : Prepared.Execution plan (Repair.words log))
    (cuts : ∀ qs rs g, Bridged plan qs rs g → ∃ k, CutInput plan.left plan.right g k) :
    ∃ t qs rs, Repair.Rebuild plan rs log t ∧ Cost.Meter plan (Repair.words log) qs rs ∧
      WithCuts plan qs rs t.heap := by
  obtain ⟨u,qs,rs,go,w,meter,same⟩ := a
  obtain ⟨f,cut⟩ := cuts _ _ _ w
  obtain ⟨t,next_,out⟩ := renewShortcutsCoreRoutine_runs cut.left cut.right
  obtain ⟨v,run,eq⟩ := Repair.restore_cut (p:=plan) (log:=log) (rs:=rs) go same next_
  exact ⟨v,qs,rs,run,meter,by rw [eq];exact ⟨_,_,w,cut,out⟩⟩

structure CleanJoin (job : Work root I J K G u b flip p xs h f src out)
    (ls rs : Tip.Register) (plan : Plan) (a : Join plan) where
  old : Heap
  rebuilt : WithCuts plan a.qs a.rs old
  base : Heap
  scrubbed : CutUndo.Cleaned job (ls 5) (rs 5) old base
  stage : CutUndo.Scratch
  wash : Washed job plan a.book base stage
  l : DisjointCoreBack.Segment
  r : DisjointCoreBack.Segment
  west : l.Ready stage.heap
  east : r.Ready (l.result 4 stage.heap)
  args : siteArgs l r = siteArgs plan.west plan.east
  count : l.fresh.length + r.fresh.length = plan.count
  away : ∀ i, Watch plan f i → l.Outside i ∧ r.Outside i
  finalHeap : a.t.heap = siteHeap l r stage.heap

theorem CutSetup.join {log : Repair.Journal} {book : Indexing.Old.Journal}
    (ready : CutSetup job (ls 5) (rs 5) plan book)
    (prep : Prepared.Execution plan (Repair.words log))
    (saved : CutUndo.Saved job (Repair.cuts log))
    (cuts : ∀ qs rs g, Bridged plan qs rs g → ∃ k, CutInput plan.left plan.right g k)
    (live : ∀ qs res g, WithCuts plan qs res g →
      ∀ i, CutUndo.Targets job (ls 5) (rs 5) i → i ∈ g) :
    ∃ a : Join plan, a.log = Repair.suppress log (ls 5) (rs 5) ∧
      a.book = book ∧ Nonempty (CleanJoin job ls rs plan a) := by
  have start : Prepared.Execution plan (Repair.words (Repair.suppress log (ls 5) (rs 5))) := by
    rw [Repair.words_suppress];exact prep
  obtain ⟨t,qs,res,run,meter,out⟩ :=
    Prepared.rebuild_runs (log:=Repair.suppress log (ls 5) (rs 5)) start cuts
  obtain ⟨v,clear,_,clean⟩ := CutUndo.scrub_runs saved _ _ (live _ _ _ out)
  obtain ⟨z,wash,l,r,left,right,e,c,away⟩ := ready.rows _ _ _ _ out clean
  rw [←Repair.cuts_suppress] at clear
  obtain ⟨a,eq,eq',log,record,heap⟩ := Join.build run meter out clear wash.run left right e c
  rw [← eq,← eq'] at out
  subst book
  exact ⟨a,log,rfl,⟨t.heap,out,v.heap,clean,z,wash,l,r,left,right,e,c,away,heap⟩⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish
