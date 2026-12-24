module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PreCommit
import Mathlib.Tactic

/-! Splicing the archive preserves the old pivot pointer. Reindexing writes hit fields only at vacancies. -/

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
open Hull (Field)
variable {us : List Reindex.Update} {n : ℕ} {pointer : Word}
def GuardedNinth (h g : Heap) := ∀ i n, Field h i 9 (.ptr n) → Field g i 9 (.ptr n)

theorem GuardedNinth.trans (a : GuardedNinth h g) (b : GuardedNinth g k) :
    GuardedNinth h k := fun i j m => b i j (a i j m)

theorem ninth_update (h : Heap) (o : Option ℕ) (j : Fin 10) (val : Word)
    (ne : j ≠ 9) : GuardedNinth h (updField h o j val) := by
  intro i n m
  cases o
  · exact m
  exact m.keep (.inr ne.symm)

theorem ninth_space {f : Fin 4 → Fin 10} (space : Reindex.Space h f i n us) :
    GuardedNinth h (Reindex.apply h us) := by
  obtain ⟨_,k,lk,_,empty,rfl⟩ := space
  intro v n m
  apply m.keep
  by_contra! eq
  obtain ⟨rfl,at_⟩ := eq
  obtain ⟨_,rd,ptr⟩ := m
  cases Option.some.inj (lk.symm.trans rd)
  rw [at_,empty] at ptr
  contradiction

theorem ninth_route {l : Line} (route : Reindex.Route h l v n us) :
    GuardedNinth h (Reindex.apply h us) := by
  obtain ⟨_,_,step⟩ := route
  cases e : l.route with
  | none =>
    rw [e] at step
    obtain ⟨_,_,_,_,_,_,space⟩ := step
    exact ninth_space space
  | some i =>
    rw [e] at step
    exact ninth_space step

theorem ninth_facing {z : SiteData} (face : Reindex.Facing h z d us) :
    GuardedNinth h (Reindex.apply h us) := by
  obtain ⟨_,_,step⟩ := face
  split at step
  · obtain ⟨l,_,_,_,step⟩ := step
    cases e : l.hitB with
    | none =>
      rw [e] at step
      change us = [] at step
      subst us
      exact fun _ _ m => m
    | some v =>
      rw [e] at step
      exact ninth_route step
  subst us
  exact fun _ _ m => m

theorem ninth_origin {z : SiteData} (org : Reindex.origin h z d us) :
    GuardedNinth h (Reindex.apply h us) := by
  obtain ⟨_,_,step⟩ := org
  split at step
  · obtain ⟨_,i,_,_,rfl⟩ := step
    exact ninth_update _ (some i) (if d then 4 else 5) _ (by cases d <;> decide)
  subst us
  exact fun _ _ m => m

theorem ninth_writes {z : SiteData} (step : Reindex.Writes h z d us) :
    GuardedNinth h (Reindex.apply h us) := by
  obtain ⟨_,_,rfl,org,face⟩ := step
  rw [Reindex.apply,List.foldl_append]
  exact (ninth_origin org).trans (ninth_facing face)

theorem ninth_path {zs : List SiteData} (path : Reindex.Path h zs us) :
    GuardedNinth h (Reindex.apply h us) := by
  induction path with
  | nil => exact fun _ _ m => m
  | cons lo hi _ _ ih =>
    rw [Reindex.apply,List.foldl_append,List.foldl_append]
    exact ((ninth_writes lo).trans (ninth_writes hi)).trans ih

theorem ninth_segment (ready : l.Ready h) {j : Fin 10} (ne : j ≠ 9) :
    GuardedNinth h (l.result j h) := by
  apply (ninth_path ready.slots).trans
  let g := Reindex.apply h l.updates
  have same : GuardedNinth g (Anchor.applyAll g (Anchor.batch l.fresh)) := by
    rintro i n ⟨_,lk,go⟩
    obtain ⟨_,rd,keep⟩ := Anchor.preserve _ _ _ _ lk
    exact ⟨_,rd,(keep 9 (by decide)).trans go⟩
  apply same.trans
  unfold Segment.result Ends.patch
  exact (ninth_update _ _ 1 _ (by decide)).trans ((ninth_update _ _ 0 _ (by decide)).trans
    ((ninth_update _ _ 0 _ (by decide)).trans ((ninth_update _ _ 1 _ (by decide)).trans
      (ninth_update _ _ j _ ne))))

theorem ninth_joined (done : Joined plan qs rs k) (sites : SiteProof plan f) :
    ∃ g, WithCuts plan qs rs g ∧ (∀ i, Watch plan f i → k.lookup i = g.lookup i) ∧
      GuardedNinth g k ∧ k.keys = g.keys := by
  obtain ⟨g,l,r,cut,lp,rp,eq,_,rfl⟩ := done.rows
  obtain ⟨l',r',lp',rp',eq',off⟩ := sites _ _ _ cut
  obtain ⟨u,go,old,_⟩ := spliceSitesCoreRoutine_runs lp rp
  obtain ⟨v,run,new,_⟩ := spliceSitesCoreRoutine_runs lp' rp'
  rw [eq] at go
  rw [eq'] at run
  have same := old.symm.trans ((congrArg Store.heap (deterministic go run)).trans new)
  refine ⟨g,cut,?_,(ninth_segment lp (j:=4) (by decide)).trans
    (ninth_segment rp (j:=5) (by decide)),by rw [siteHeap,Segment.domain,Segment.domain]⟩
  intro i m
  rw [same,siteHeap,(off _ m).2.keep,(off _ m).1.keep]

end DCH.Unified.Merger.PhysMergerFinal.Finish
