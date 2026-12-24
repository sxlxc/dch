module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseFramed
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseMachineReady
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseMachineFrame
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseMachineRun
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseMachineStop
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseTally
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseEnergy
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
namespace Fuse
open DisjointCoreCreate Chord
variable {x dst : Data} {root : ℕ} {h g base k : Heap}
  {u c : Cut} {d b : Bool} {l r : Loc} {pre vs tail us : List Loc}
  {cs gone : List Cut} {t : TieBookWrapper.Mem}


open TieBookWrapper (Row)
open AdjacentRun
variable {i : ℕ} {v : Loc} {extra : List ℕ} {row : Row}

open GraphRows
variable {tab : IncidentTable} {placedHeap : Heap} {job : Job} {j : Fin 10}

open SpineCore.Init Overlay Extract
variable {J A : Inputs} {K : Finset Point} {name : Name} {τ : Params}
  {C D : SpineCore.Columns}

variable {f : Heap} {s₀ : Machine.Board} {old : Data} {ps ss qs : List SiteData}

def ScheduleOK (J : Inputs) (K : Finset Point) (old src : Data) (ss : List SiteData) : Prop :=
  ∀ᶠ τ in levels, (painted τ J K).Legal ∧ (∀ d, Tracked src (painted τ J K) τ d) ∧
    Planned τ (painted τ J K) old src (jobs ss)

/-- Loop result for the selected interval, with a simultaneous bound on the
pin refresh which preceded this loop. -/
theorem run (initial : Ready J K name root x h) (sp : Split s₀.heap g f)
    (mask : Compressed x h g) (seq : spine x = ps ++ ss ++ qs)
    (geo : ScheduleOK J K old x ss)
    (cur : Machine.Queued root (Machine.sentinel qs) ss s₀) :
    ∃ s₁ dst q k ticks,
      Machine.program.Runs s₀ s₁ (Machine.rate * ticks + 47 * ss.length + 1)
        (s₀.size + 6 * ss.length) ∧
      Split s₁.heap k f ∧ Compressed dst q k ∧ Ready J K name root dst q ∧
      Nonempty (Relabeled x dst) ∧ (∀ᶠ τ in levels, SpacingAt τ (painted τ J K) dst) ∧
      ticks + energy dst ≤ energy x + 8 * ss.length ∧
      (∀ᶠ τ in levels, ∀ d, Selective.bill x τ (Axis.columns τ (painted τ J K) x) d ss ≤
        1035 * ss.length + ticks) := by
  have access : Machine.Access (fun τ => painted τ J K) root (Ready J K name root) x :=
    Machine.access (preserved J K name root) (fun r => r.toSupplied)
  have ok := framed J K name root f
  obtain ⟨r,m⟩ := initial.extend sp mask
  have execute := Executing.start ok r seq geo
  obtain ⟨_,_,_,live,_⟩ := initial.graph
  obtain ⟨s₁,dst,b,ticks,loop,acts,packed,_⟩ :=
    Machine.program_runs (access.frame (frame:=f) ok) execute m seq (Machine.sentinel_ne live seq) cur
  have done_ := (show Executing (fun τ => painted τ J K) (Framed J K name root f)
    old x x (h ∪ f) (jobs ss ++ []) from by rw [List.append_nil]; exact execute).run ok acts
  obtain ⟨q,k,ready,comp,split⟩ := Framed.extract done_.represented packed
  obtain ⟨_,_,_,final,_⟩ := ready.graph
  have sub : ss.Sublist (spine x) := by
    rw [seq];exact (List.sublist_append_right ps ss).trans (List.sublist_append_left _ qs)
  exact ⟨s₁,dst,q,k,ticks,loop,split,comp,ready,done_.label,done_.done,acts.cost,
    execute.charged ok acts sub final.graph (ready.logic.complete done_.done)⟩

end Fuse

end DCH.Unified.Merger.PhysMergerFinal.Finish
