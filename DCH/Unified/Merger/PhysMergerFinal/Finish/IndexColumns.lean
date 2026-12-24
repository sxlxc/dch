module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexProjection
import Mathlib.Tactic

/-! Physical separation of the incident columns and the projected lane. -/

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

def Columns (job : Work root I J K G u b flip p xs h f src out)
    (k : Heap) (tab : IncidentTable) : Prop := ∀ v ∈ job.data.all,
    TaggedLane.ViewIndex job.ext v (tab v) (TaggedLane.MaskedAt job.x h v) ∧
    ∃ r, k.lookup (tab v).addr = some r ∧
      ∀ j, r (edgeFields j) = optPtr ((tab v).hitSites j)

theorem active {a' : HitBalance.Slot} (m : a' ∈ HitBalance.slots x d) :
    (layout x tab).mutable (address (layout x tab) a') := by
  rcases a' with v|c
  · have mv : v ∈ x.lane d := by simpa [HitBalance.slots] using m
    exact .inr (List.mem_map.mpr ⟨_,in_all mv,rfl⟩)
  have mc : c ∈ x.cuts d := by simpa [HitBalance.slots] using m
  exact .inl (List.mem_map.mpr ⟨_,Cut.both mc,rfl⟩)

theorem Projection.no_lane (pr : Projection job left right x σ) (actual : Start.Built job)
    (edit : PerturbedEdit I K b p xs J G flip) (loc : Located job tab)
    (mv : v ∈ job.data.all) (eq : i = v.addr ∨ i = v.cache) :
    ¬ (layout x (Indexing.mapped job σ tab)).mutable i := by
  obtain ⟨sd,n⟩ := side_of_all mv
  rintro (m|m)
  · obtain ⟨c,mc,key⟩ := List.mem_map.mp m
    obtain ⟨d,q,mq,e⟩ := pr.cut_mem mc
    have off := locator_off (surviving_shadow actual edit d) n (List.Subset.refl _)
    have key' : i ∈ (surviving job d).flatMap Cut.ids := List.mem_flatMap.mpr
      ⟨_,mq,(e.trans key) ▸ List.mem_cons_self⟩
    exact eq.elim (fun r => off.1 (r ▸ key')) (fun r => off.2 (r ▸ key'))
  obtain ⟨u,mu,e⟩ := List.mem_map.mp m
  rw [pr.all] at mu
  obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mu
  rw [pr.mapped_eq _ mq] at e
  exact table_away actual edit loc (limb_loc n
    (show i ∈ [v.addr,v.cache] by simpa using eq)) _ mq e

end Indexing
namespace WiredBatch
variable (batch : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
  (actual : Start.Built job) (edit : PerturbedEdit I K b p xs J G flip)
  (w₀ : Fresh archive ps b false sta change wire w)
  (e₀ : Fresh archive ps b true sta change wire e')
  (run : WithCuts (proposal job events div jobs pair w e' win) qs rs finalHeap)
include batch actual edit w₀ e₀ run


theorem columns {left right : Word} (clean : CutUndo.Cleaned job left right finalHeap k) :
    ∃ tab, Located job tab ∧ Columns job k tab := by
  obtain ⟨tab,ids,loc,seen⟩ := batch.incidents actual edit w₀ e₀ run clean
  refine ⟨tab,loc,?_⟩
  intro v mv
  obtain ⟨idx,lk⟩ := seen v mv
  refine ⟨idx,_,lk,fun j => ?_⟩
  let zs := reheader (siteLinkHeap w e' pair.r.output.heap) jobs
  have tags := (assigned_frame tab zs ids v).2.2.2
  rw [←tags]
  fin_cases j <;> rfl


variable (left : Chosen ls rt beforeHeap low_) (right : Chosen ls rt beforeHeap high_)
  (clean : CutUndo.Cleaned job (ls 5) (rt 5) finalHeap k)
  (pr : Projection job (ls 5) (rt 5) x σ)
include left right clean pr

theorem pins (loc : Located job tab) (col : Columns job k tab) :
    PinsAt (layout x (Indexing.mapped job σ tab)) x k := by
  refine ⟨pr.links (batch.links_after actual edit w₀ e₀ run clean),?_,?_,?_⟩
  · intro v mv
    have mem := mv
    rw [pr.all] at mv
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mv
    obtain ⟨⟨⟨_,lk,ptr,_⟩,_⟩,_,rd,_⟩ := col u mu
    obtain ⟨_,after,eq⟩ := batch.path_after actual edit w₀ e₀ run mu _ lk
    refine ⟨?_,?_,.inr (List.mem_map.mpr ⟨_,mem,rfl⟩),?_,?_⟩
    · rw [pr.addr _ mu]
      refine ⟨_,(clean.lanes actual edit mu).1.trans after,?_⟩
      simp only [layout,pr.mapped_eq _ mu]
      exact (eq 6 (by decide)).trans ptr
    · simp only [layout,pr.mapped_eq _ mu]
      exact Finmap.mem_of_lookup_eq_some rd
    · simp only [layout,pr.mapped_eq _ mu]
      exact decide_eq_false (pr.clear actual edit loc mu)
    exact pr.no_lane actual edit loc mu (.inl (pr.addr _ mu))
  · intro v mv
    rw [pr.all] at mv
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mv
    exact pr.no_lane actual edit loc mu (.inr (pr.cache _ mu))
  intro z mz
  obtain ⟨d,n⟩ : ∃ d, z ∈ x.cuts d :=
    (List.mem_append.mp mz).elim (fun m => ⟨false,m⟩) (fun m => ⟨true,m⟩)
  obtain ⟨c,mc,key,no,no'⟩ := pr.cut d _ n
  obtain ⟨_,rd,_⟩ := batch.old_cut_hits actual edit w₀ e₀ left right run clean mc no no'
  rw [key] at rd
  have mem := List.mem_map_of_mem (f:=Cut.addr) mz
  exact ⟨Finmap.mem_of_lookup_eq_some rd,.inl mem,decide_eq_true mem⟩

end WiredBatch

end DCH.Unified.Merger.PhysMergerFinal.Finish
