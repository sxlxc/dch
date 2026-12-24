module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutLinksReady
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexUnique
import Mathlib.Tactic

/-! Renewal and the second cut pass preserve the incident indices, origin columns, and washed hit records. -/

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
  {job : Start.Work root I J K G u b flip p xs h f src out} {bg : Basis job}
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

open CrossingWire (Item WireStore wireArgs wireCrossingsRoutine)
variable {wire : WireStore} {post boxes : Heap} {ps : List Item} {jobs : List Job}

open Retiring
variable {low_ : Choice job false} {high_ : Choice job true} {g : Heap}
  {u' : Store (16+16) 10}

open TieBookWrapper (Row)
variable {i : ℕ} {v : Loc} {d : Bool} {tab : IncidentTable}
  {x : Data} {cs : List Cut} {r : Row} {k : Heap} {idx : IncidentRec}

open GuardWindow
open LocalSearch (Clipped Fence)
open CrossingWire (restrictRows restrictRows_lookup QueueRows)
open SymbolicBridgeSearch (SymSepRow TaggedPointRow)
variable {finalHeap phy : Heap} {e : Event} {ys : List Event}

open ArchivePath (Walk)
open BackPrep (FreshSites siteLinkHeap)
open CrossingWire (sideSites)
variable {first : First a target elapsed τ} {sta change : List SiteData}
  {l r' : DisjointCoreBack.Segment}
  {west : low_.Input} {east : high_.Input} {lane : Fin 16 → Word}

open BackChain (Preparation)
open RenewPrep (laneTail)
variable {w : FreshSites l} {e' : FreshSites r'}

variable {plan : Plan} {win : Hull.Window} {qs : List GuardWindow.Queue.Ticket} {rs : List SearchResult}

variable {beforeHeap : Heap} {ls rt : Tip.Register} {c : Cut} {z : Choice job d}
  {pair : Pair low_.blank high_.blank ⟨lane,wire.heap⟩}


theorem assigned_frame (tab : IncidentTable) (jobs : List Job) (ids : List ℕ) (v : Loc) :
    let n := DisjointCoreBack.assigned tab jobs ids v
    n.addr = (tab v).addr ∧ n.originLeftSite = (tab v).originLeftSite ∧
    n.originRightSite = (tab v).originRightSite ∧ n.hitSites = (tab v).hitSites := by
  unfold DisjointCoreBack.assigned
  generalize jobs.zip ids = all
  induction all generalizing tab with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons p tail ih => exact ih (tab.assign (p.1.owner p.2))

namespace WiredBatch
variable (batch : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
  (actual : Start.Built job) (edit : PerturbedEdit I K b p xs J G flip)
  (w₀ : Fresh archive ps b false sta change wire w)
  (e₀ : Fresh archive ps b true sta change wire e')
  (run : WithCuts (proposal job events div jobs pair w e' win) qs rs finalHeap)
include batch actual edit w₀ e₀ run


theorem incidents {left right : Word} (clean : CutUndo.Cleaned job left right finalHeap k) :
    ∃ (tab : IncidentTable) (ids : List ℕ), Retiring.Located job tab ∧
      ∀ v ∈ job.data.all, TaggedLane.ViewIndex job.ext v (tab v) (TaggedLane.MaskedAt job.x h v) ∧
        k.lookup (tab v).addr =
          some (incidentRow (DisjointCoreBack.assigned tab
            (reheader (siteLinkHeap w e' pair.r.output.heap) jobs) ids v)) := by
  obtain ⟨middle,bridge,keep,_⟩ := batch.withCuts_keep actual edit pair w₀ e₀ run
  obtain ⟨tmp,ids,drain,_,_,tab,table,ins⟩ := bridge.rows
  have loc := batch.located actual edit pair w₀ e₀ drain table
  refine ⟨tab,ids,loc,?_⟩
  intro v mv
  obtain ⟨idx,read,addr⟩ := loc v mv
  have live : (tab v).addr ∈ bg.ext := addr.symm ▸ Finmap.mem_of_lookup_eq_some ((bg.index _ mv _ read).trans read.record)
  have wireLive := batch.ext_in live
  have off (d) : (tab v).addr ∉ limbs job d :=
    fun n => table_away actual edit loc n _ mv rfl
  have row := (ins.table _ mv).record
  change middle.lookup (DisjointCoreBack.assigned tab
    (reheader (siteLinkHeap w e' pair.r.output.heap) jobs) ids v).addr = _ at row
  rw [(assigned_frame _ _ _ _).1] at row
  refine ⟨⟨?_,?_⟩,(clean.incident actual edit loc mv).trans
    ((keep _ (Finmap.mem_of_lookup_eq_some row) wireLive (off false) (off true)).trans row)⟩
  · rw [addr]
    exact read.loc
  obtain ⟨ev,sep,_⟩ := batch.event_off (fun n => batch.off n live)
  have orig := (table.rows _ mv).record
  rw [drain.keep _ ev sep,proposal,batch.keep_ext w₀ e₀ live] at orig
  have st := pair.read_at_end (X:={(tab v).addr})
    (Finset.singleton_subset_iff.mpr (Finmap.mem_keys.mpr wireLive))
    (Finset.disjoint_singleton_left.mpr (fun m => off false
      (pair.left.writes_in (Finset.mem_union_left _ (Finset.mem_union_left _ m)))))
    (Finset.disjoint_singleton_left.mpr (fun m => off true
      (pair.right.writes_in (Finset.mem_union_left _ (Finset.mem_union_left _ m)))))
    (tab v).addr (by simp)
  have away {sd : Bool} (z : Choice job sd) : (tab v).addr ∉ z.cs.map Cut.addr := by
    intro m
    obtain ⟨c,mc,eq⟩ := List.mem_map.mp m
    exact off sd (eq ▸ limb_cut (z.inc mc) List.mem_cons_self)
  have lk : job.ext.lookup (tab v).addr = some (incidentRow idx) := addr.symm ▸ read.record
  have same := batch.inc _ _ ((batch.scrub.batch.away (away low_) (away high_)).trans (show bg.ext.lookup (tab v).addr = _ from addr.symm ▸ (bg.index _ mv _ read).trans read.record))
  exact (lk.trans same.symm).trans (st.symm.trans orig)

end WiredBatch

end DCH.Unified.Merger.PhysMergerFinal.Finish
