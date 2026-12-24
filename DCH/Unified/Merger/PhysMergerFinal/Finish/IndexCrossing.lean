module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexHeaders
import Mathlib.Tactic

/-! Each newly installed crossing retains its exact bounds, line descriptors and canonical empty splitter. -/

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

variable {ids : List ℕ} {row : Row} {z y' : SiteData} {j : Job} {it : Item}
  {ss : List SiteData} {word : Word}

end Indexing
namespace WiredBatch
variable {ids : List ℕ}
variable (batch : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
  (actual : Start.Built job) (edit : PerturbedEdit I K b p xs J G flip)
  (w₀ : Fresh archive ps b false sta change wire w)
  (e₀ : Fresh archive ps b true sta change wire e')
  (data : Allocated job (proposal job events div jobs pair w e' win) k archive boxes ids bg)
include batch actual edit w₀ e₀ data

variable {it : Item} {site : SiteData}

theorem crossing_body (m : it ∈ ps) (mr : (i,r) ∈ it.body) : k.lookup i = some r := by
  have inv := batch.after_.inventory
  have rd : boxes.lookup i = some r := inv.bodyRows it m _ mr
  have free : i ∉ archive := fun n => batch.outside n (Finmap.mem_of_lookup_eq_some rd)
  have no : i ∉ sites jobs := by
    rw [batch.order.sites]
    intro mh
    obtain ⟨q,mq,e⟩ := List.mem_map.mp mh
    exact CrossingWire.body_not_header inv.unique m mq mr e.symm
  have off {d : Bool} : i ∉ (sideSites ps d).map SiteData.addr := by
    intro n
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp n
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mz
    exact no (by rw [batch.order.sites];exact List.mem_map_of_mem (List.mem_filter.mp mq).1)
  have same := data.static i (.inr (Finmap.mem_of_lookup_eq_some rd))
    (by rw [proposal,reheader_sites];exact no)
  have low : i ∉ w.crossing := by rw [w₀.crossing];exact off
  have high : i ∉ e'.crossing := by rw [e₀.crossing];exact off
  refine same.trans ((link_same (fun n => free (e₀.live _ n)) high).trans
    ((link_same (fun n => free (w₀.live _ n)) low).trans ?_))
  exact (batch.rows actual edit pair (aux_in (.inr (Finmap.mem_of_lookup_eq_some rd)))).trans
    (inv.split.read rd)

theorem crossing_image (prep : Prepared (proposal job events div jobs pair w e' win))
    (m : it ∈ ps) :
    let plan := proposal job events div jobs pair w e' win
    Indexing.Snapshot plan k (Indexing.allocated plan.jobs ids it.site) := by
  intro plan
  apply data.image prep (in_jobs batch.order plan.frame m)
  · exact batch.crossing_body actual edit w₀ e₀ data m
      (by simp [Item.body,Item.site,CrossingWire.Edges.rows,CrossingWire.Edges.site])
  · exact batch.crossing_body actual edit w₀ e₀ data m
      (by simp [Item.body,Item.site,CrossingWire.Edges.rows,CrossingWire.Edges.site])
  intro l ml
  apply batch.crossing_body actual edit w₀ e₀ data m
  rcases ml with ml|ml <;>
    by_cases e : it.edges.east = true <;>
    simp [Item.site,CrossingWire.Edges.site,e] at ml <;> subst l
  all_goals simp [Item.body,CrossingWire.Edges.rows]

omit actual edit w₀ e₀ in
theorem crossing_keys (m : it ∈ ps) (n : i ∈ (Indexing.allocated
    (proposal job events div jobs pair w e' win).jobs ids it.site).ids) :
    i ∈ boxes ∨ i ∈ ids := by
  obtain ⟨j,_,u,mu,_,_,eq⟩ := data.assignment (in_jobs batch.order _ m)
  rw [eq] at n
  by_cases yes : i = u
  · exact .inr (yes.symm ▸ mu)
  apply Or.inl
  rw [←Finmap.mem_keys,batch.after_.inventory.allocated,List.mem_toFinset]
  apply List.mem_flatMap.mpr
  refine ⟨_,m,?_⟩
  by_cases e : it.edges.east = true <;>
    simp [Item.site,Item.addrs,CrossingWire.Edges.rows,CrossingWire.Edges.site,
      SiteData.assign,SiteData.ids,Job.owner,e,yes] at n ⊢ <;> tauto

end WiredBatch

end DCH.Unified.Merger.PhysMergerFinal.Finish
