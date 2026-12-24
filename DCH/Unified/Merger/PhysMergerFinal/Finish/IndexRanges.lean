module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexNames
import Mathlib.Tactic

/-! Frame conditions for every archive update in the two-site splice. -/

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


open Indexing
open HitBalance (edge)
variable {σ : Loc → Loc} {keep : Bool → List SiteData}

namespace Indexing
variable {left right : Word}

end Indexing
namespace WiredBatch
variable (batch : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
  (actual : Start.Built job) (edit : PerturbedEdit I K b p xs J G flip)
  (w₀ : Fresh archive ps b false sta change wire w)
  (e₀ : Fresh archive ps b true sta change wire e')
  (run : WithCuts (proposal job events div jobs pair w e' win) qs rs finalHeap)
include batch actual edit w₀ e₀ run

variable {left right : Word} (clean : CutUndo.Cleaned job left right finalHeap k)
  (prep : Prepared (proposal job events div jobs pair w e' win))

variable (pr : Projection job left right x σ) (loc : Located job tab)
  {ids : List ℕ} {ss : List SiteData}
  (data : Allocated job (proposal job events div jobs pair w e' win) k archive boxes ids bg)

include prep pr loc

theorem clear_all (m : Watch (proposal job events div jobs pair w e' win) f i) :
    ¬(layout x (Indexing.mapped job σ tab)).mutable i := by
  have mark : Marked job.data (emitted events) f i := prep.marked m
  obtain ⟨_,old,_⟩ := batch.watch actual edit mark
  rintro (hit|hit)
  · obtain ⟨c,n,rfl⟩ := List.mem_map.mp hit
    obtain ⟨d,q,mq,e⟩ := pr.cut_mem n
    exact old d (e ▸ limb_cut mq List.mem_cons_self)
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp hit
  rw [pr.all] at mv
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mv
  rw [pr.mapped_eq _ mu] at mark
  obtain ⟨_,idx,key⟩ := loc u mu
  have live : (tab u).addr ∈ bg.ext := key.symm ▸ Finmap.mem_of_lookup_eq_some ((bg.index _ mu _ idx).trans idx.record)
  rcases mark with (⟨d,n⟩|n)|n
  · obtain ⟨_,_,bridge,_⟩ := run.rows
    obtain ⟨_,_,drain,_,_,tab',table,_⟩ := bridge.rows
    have loc' := batch.located actual edit pair w₀ e₀ drain table
    rw [(ptr_of_located loc mu).eq (ptr_of_located loc' mu)] at n
    exact table.index _ mu d n
  · exact (batch.event_off (fun m => batch.off m live)).2.1 n
  exact bg.disjoint _ live n

include data
omit run w₀ e₀ in
theorem separated_new (pieces : NewRows (proposal job events div jobs pair w e' win)
    k archive boxes ids ss) (hit : i ∈ ss.flatMap SiteData.ids) :
    i ∉ bg.ext ∧ Quiet (layout x (Indexing.mapped job σ tab))
      (proposal job events div jobs pair w e' win) f x i := by
  obtain ⟨z,mz,n⟩ := List.mem_flatMap.mp hit
  have safe : i ∉ bg.ext ∧ ¬Watch (proposal job events div jobs pair w e' win) f i := by
    rcases (pieces _ mz).2 _ n with m|m
    · refine ⟨batch.off (aux_in m),fun yes => ?_⟩
      obtain ⟨_,_,low,high⟩ := batch.watch actual edit (prep.marked yes)
      exact m.elim low high
    exact ⟨(data.fresh _ m).1,(data.fresh _ m).2.1⟩
  have old (d) : i ∉ limbs job d := fun m => safe.1
    (Finmap.mem_keys.mp (bg.limbs_in d actual edit m))
  refine ⟨safe.1,?_,safe.2,?_⟩
  · rintro (hit|hit)
    · obtain ⟨c,mc,rfl⟩ := List.mem_map.mp hit
      obtain ⟨d,q,mq,e⟩ := pr.cut_mem mc
      exact old d (e ▸ limb_cut mq List.mem_cons_self)
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp hit
    rw [pr.all] at mv
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mv
    obtain ⟨_,idx,key⟩ := loc u mu
    exact safe.1 ((key.symm.trans (congrArg IncidentRec.addr (pr.mapped_eq tab mu)).symm) ▸
      Finmap.mem_of_lookup_eq_some ((bg.index _ mu _ idx).trans idx.record))
  rintro ⟨v,mv,e⟩
  rw [pr.all] at mv
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mv
  rw [pr.addr _ mu,pr.cache _ mu] at e
  obtain ⟨d,md⟩ := side_of_all mu
  exact old d (limb_loc md (by simpa using e))

include clean
theorem margin (pieces : NewRows (proposal job events div jobs pair w e' win)
    k archive boxes ids ss) (d : Bool) :
    Margin (layout x (Indexing.mapped job σ tab))
      (Watch (proposal job events div jobs pair w e' win) f) x k
      (select (bg.segment ps sta change d) ss) := by
  refine ⟨fun _ m => batch.side_quiet actual edit w₀ e₀ run clean prep pr loc m,
    fun _ m => (batch.separated_new actual edit prep pr loc data pieces m).2,?_⟩
  intro v mv m
  rw [pr.all] at mv
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mv
  obtain ⟨d,md⟩ := side_of_all mu
  rw [pr.cache _ mu] at m
  exact (batch.watch actual edit (prep.marked m)).2.1 d (limb_loc md (by simp))

end WiredBatch

end DCH.Unified.Merger.PhysMergerFinal.Finish
