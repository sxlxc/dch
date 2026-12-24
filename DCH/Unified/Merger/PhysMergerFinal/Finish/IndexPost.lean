module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexLegacy
import Mathlib.Tactic

/-! Sites retained from the exterior and the archive header survive installation and both cut renewals. -/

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

theorem Legacy.no_cut (a : Legacy job.x root i) (m : c ∈ surviving job d) : i ∉ c.ids := by
  intro n
  obtain ⟨_,_,_,_,live,_⟩ := job.post.indices
  exact a.separate (SpineFront.archiveOff.old live.graph (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨_,Cut.both (CutList.retained_mem.mp m).1,n⟩))) rfl

theorem Legacy.limb (a : Legacy job.x root i) (actual : Start.Built job)
    (edit : PerturbedEdit I K b p xs J G flip) (loc : Located job tab) (no : i ≠ root)
    (d : Bool) : i ∉ limbs job d := by
  intro m
  rcases Finset.mem_insert.mp m with m|m
  · exact no m
  rcases Finset.mem_union.mp m with m|m
  · obtain ⟨_,mc,n⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp m)
    exact a.no_cut mc n
  obtain ⟨_,mv,n⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp m)
  obtain ⟨one,two,_⟩ := a.index actual edit loc (in_all mv)
  rcases List.mem_cons.mp n with e|n
  · exact one e.symm
  exact two (List.mem_singleton.mp n).symm

theorem Legacy.away (a : Legacy job.x root i) (actual : Start.Built job)
    (edit : PerturbedEdit I K b p xs J G flip) (loc : Located job tab) : Away job.data i := by
  intro d n
  obtain ⟨_,m,e⟩ := List.mem_map.mp n
  exact (a.index actual edit loc (in_all m)).2.2.1 e

theorem Legacy.clear (a : Legacy job.x root i) (actual : Start.Built job)
    (edit : PerturbedEdit I K b p xs J G flip) (loc : Located job tab)
    (pr : Projection job left right x σ) :
    ¬(layout x (Indexing.mapped job σ tab)).mutable i ∧ ¬OnLane x i := by
  constructor
  · rintro (m|m)
    · obtain ⟨c,mc,rfl⟩ := List.mem_map.mp m
      obtain ⟨d,q,mq,key⟩ := pr.cut_mem mc
      exact a.no_cut mq (key ▸ List.mem_cons_self)
    obtain ⟨v,mv,eq⟩ := List.mem_map.mp m
    rw [pr.all] at mv
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mv
    rw [pr.mapped_eq _ mu] at eq
    exact (a.index actual edit loc mu).2.2.2 eq
  rintro ⟨v,mv,e⟩
  rw [pr.all] at mv
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mv
  rw [pr.addr _ mu,pr.cache _ mu] at e
  obtain ⟨n,k,_⟩ := a.index actual edit loc mu
  exact e.elim (fun r => n r.symm) (fun r => k r.symm)

theorem post_key (job : Work root I J K G u b flip p xs h f src out)
    (m : i ∈ (job.data.archive d).map SiteData.addr) :
    Legacy job.x root i ∧ i ∈ job.ext := by
  refine ⟨.inr ?_,(job.post.chains.1.path d).1.member m⟩
  rw [job.post.archive] at m
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
  have key : z ∈ job.x.archive d := (List.mem_filter.mp mz).1
  have mem : z ∈ job.x.both := by
    cases d
    · exact List.mem_append_left _ key
    exact List.mem_append_right _ key
  exact List.mem_flatMap.mpr ⟨_,mem,by simp [SiteData.ids]⟩

end Indexing

namespace WiredBatch
variable (batch : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
  (actual : Start.Built job) (edit : PerturbedEdit I K b p xs J G flip)
  (w₀ : Fresh archive ps b false sta change wire w)
  (e₀ : Fresh archive ps b true sta change wire e')
  (run : WithCuts (proposal job events div jobs pair w e' win) qs rs finalHeap)
include batch actual edit w₀ e₀ run

variable {left right : Word} (clean : CutUndo.Cleaned job left right finalHeap k)
include clean

theorem root_live : root ∈ k := by
  obtain ⟨middle,_,bridge,cut,renew⟩ := run.rows
  obtain ⟨s,t,z,sep,away⟩ := batch.duo actual edit w₀ e₀ pair bridge
  obtain ⟨u,one,two⟩ := z.results cut renew
  have old : root ∈ wire.heap := Finmap.mem_keys.mp (batch.stored.1.view.live (Finset.mem_insert_self ..))
  have old' := prep_grows pair.l (Finmap.mem_keys.mpr old)
  have before := Finmap.mem_keys.mp (prep_grows pair.r old')
  have eq := batch.protected_row actual edit pair w₀ e₀ bridge before (.inl ⟨false,Finset.mem_insert_self ..⟩)
  have live : root ∈ middle := by rw [Finmap.mem_iff,eq];exact Finmap.mem_iff.mp before
  obtain ⟨a,pub,one'⟩ := one.output
  obtain ⟨b,pub',two'⟩ := two.output
  apply clean.keep
  rw [two',←Finmap.mem_keys,updField_keys]
  apply pub'.more
  rw [Replay.frame_keys]
  refine Finset.mem_sdiff.mpr ⟨?_,?_⟩
  · rw [one',updField_keys]
    apply pub.more
    rw [Replay.frame_keys]
    refine Finset.mem_sdiff.mpr ⟨Finmap.mem_keys.mpr live,?_⟩
    intro m
    rcases Finset.mem_union.mp m with m|m
    · exact Finset.disjoint_left.mp (pair.left.off actual edit)
        (Finset.mem_union_left _ (Finset.mem_union_right _ m)) (Finset.mem_insert_self ..)
    exact sep _ (Finmap.mem_keys.mp m) old
  intro m
  rcases Finset.mem_union.mp m with m|m
  · exact Finset.disjoint_left.mp (pair.right.off actual edit)
      (Finset.mem_union_left _ (Finset.mem_union_right _ m)) (Finset.mem_insert_self ..)
  exact away _ (Finmap.mem_keys.mp m) (Finmap.mem_keys.mp old')

end WiredBatch

end DCH.Unified.Merger.PhysMergerFinal.Finish
