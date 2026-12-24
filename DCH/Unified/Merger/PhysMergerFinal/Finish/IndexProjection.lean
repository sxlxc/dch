module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexPrior
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutSetup
import Mathlib.Tactic

/-! The physical locator and cut indices are invariant under changes to owner and shortcut metadata. -/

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


namespace Indexing
open HitBalance (edge)
variable {left right : Word} {σ : Loc → Loc}

structure Projection (job : Work root I J K G u b flip p xs h f src out)
    (left right : Word) (x : Data) (σ : Loc → Loc) : Prop where
  lane : ∀ d, x.lane d = (job.data.lane d).map σ
  addr : ∀ v ∈ job.data.all, (σ v).addr = v.addr
  cache : ∀ v ∈ job.data.all, (σ v).cache = v.cache
  cut : ∀ d, ∀ z ∈ x.cuts d, ∃ c ∈ surviving job d, c.addr = z.addr ∧
    Word.ptr c.addr ≠ left ∧ Word.ptr c.addr ≠ right

def mapped (job : Work root I J K G u b flip p xs h f src out)
    (σ : Loc → Loc) (tab : IncidentTable) : IncidentTable := fun w =>
  if p : ∃ v ∈ job.data.all, σ v = w then tab p.choose else tab w

namespace Projection
variable (pr : Projection job left right x σ)
include pr

theorem all : x.all = job.data.all.map σ := by
  rw [Data.all,Data.all,pr.lane,pr.lane,List.map_append]

theorem mapped_eq (tab : IncidentTable) (m : v ∈ job.data.all) :
    mapped job σ tab (σ v) = tab v := by
  have yes : ∃ z ∈ job.data.all, σ z = σ v := ⟨_,m,rfl⟩
  rw [mapped,dite_eq_left yes]
  exact congrArg tab (address_inj job yes.choose_spec.1 m
    ((pr.addr _ yes.choose_spec.1).symm.trans ((congrArg Loc.addr yes.choose_spec.2).trans
      (pr.addr v m))))

theorem addresses {vs : List Loc} (sub : vs ⊆ job.data.all) :
    (vs.map σ).map Loc.addr = vs.map Loc.addr := by
  rw [List.map_map]
  exact List.map_congr_left fun v m => pr.addr v (sub m)

theorem links (a : Links job.data k) : Links x k := by
  refine ⟨fun d => ?_,fun d => ?_,?_⟩
  · rw [pr.lane,pr.addresses (fun _ m => inAll m)]
    exact a.unique d
  · rw [pr.lane]
    have same (vs : List Loc) (sub : vs ⊆ job.data.all)
        (path : DisjointCoreCreate.Mark.path k vs) :
        DisjointCoreCreate.Mark.path k (vs.map σ) := by
      induction vs with
      | nil => trivial
      | cons v vs ih =>
        obtain ⟨⟨r,rd,n,cache⟩,tail⟩ := path
        have mv := sub List.mem_cons_self
        have rest : vs ⊆ job.data.all := fun _ m => sub (.tail _ m)
        refine ⟨⟨r,?_,?_,?_⟩,ih rest tail⟩
        · rw [pr.addr v mv];exact rd
        · rw [InitLane.first,pr.addresses rest];exact n
        rw [pr.cache v mv];exact cache
    exact same _ (fun _ m => inAll m) (a.path d)
  intro v m
  rw [pr.all] at m
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp m
  rw [pr.addr u mu,pr.cache u mu]
  exact a.back _ mu

theorem cut_mem (m : c ∈ x.cuts false ++ x.cuts true) :
    ∃ d, ∃ q ∈ surviving job d, q.addr = c.addr := by
  obtain ⟨d,n⟩ : ∃ d, c ∈ x.cuts d :=
    (List.mem_append.mp m).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  obtain ⟨q,mq,key,_⟩ := pr.cut d _ n
  exact ⟨_,_,mq,key⟩

theorem clear (actual : Start.Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (where_ : Located job tab) (mv : v ∈ job.data.all) :
    (tab v).addr ∉ (x.cuts false ++ x.cuts true).map Cut.addr := by
  intro m
  obtain ⟨c,mc,eq⟩ := List.mem_map.mp m
  obtain ⟨d,q,mq,key⟩ := pr.cut_mem mc
  exact table_away actual edit where_ (limb_cut (job:=job) mq List.mem_cons_self)
    _ mv (key.trans eq).symm

theorem unique (actual : Start.Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (where_ : Located job tab) (body : x.bodyIds.Nodup) :
    UniqueAddress (layout x (mapped job σ tab)) x := by
  refine ⟨body,?_,?_⟩
  · intro v mv w mw eq
    rw [pr.all] at mv mw
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mv
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mw
    change (mapped job σ tab (σ q)).addr = (mapped job σ tab (σ z)).addr at eq
    rw [pr.mapped_eq _ mq,pr.mapped_eq _ mz] at eq
    exact congrArg σ ((layout_unique actual edit where_).1 q mq z mz eq)
  intro i m
  rw [pr.all] at m
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mv
  change (mapped job σ tab (σ u)).addr ∉ _
  rw [pr.mapped_eq _ mu]
  exact pr.clear actual edit where_ mu

end Projection
end Indexing

end DCH.Unified.Merger.PhysMergerFinal.Finish
