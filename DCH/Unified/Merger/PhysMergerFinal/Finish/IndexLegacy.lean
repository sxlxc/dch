module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexSource
import Mathlib.Tactic

/-! Surviving archive and root addresses are disjoint from both the old lane assets and the incoming packet. -/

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


open SpineFront ArchivePath TaggedLane CutList Extract Crossing Sweep
namespace Indexing

variable {base old owned beforeHeap ext dst : Heap} {us : List Loc}
  {z : Loc} {lo hi : Loc} {rows : List (Bool × SiteData)} {ls rg : List ℕ}
  {mk : Anchors} {s₀ : SpineFront.Machine} {ws : Port → Word}


def Legacy (x : Data) (root i : ℕ) := i = root ∨ i ∈ x.both.flatMap SiteData.ids

theorem Legacy.mem (a : Legacy x root i) : i ∈ x.ids root :=
  List.mem_cons.mpr ((show i = root ∨ i ∈ x.both.flatMap SiteData.ids from a).imp_right
    (List.mem_append_right _))

theorem Legacy.separate {j} (a : Legacy x root i) (off : archiveOff x root j) : j ≠ i := by
  rintro rfl
  exact (show j = root ∨ j ∈ x.both.flatMap SiteData.ids from a).elim off.1 off.2

theorem Legacy.packet (a : Legacy x root i)
    (post : PostSlab root I J K G u b false p xs h f (low s₀) owned beforeHeap x mk lo hi rows ls rg)
    (change : guardChange x mk lo hi false xs beforeHeap ext root us)
    (live : ViewGraph x root base old tab) (ov : SpineOverlay x old h)
    (log : StageLog x root lo mk.pivot hi false tab ws ext dst (ids rows))
    (edit : PerturbedEdit I K b p xs J G false) (sep : owned.Disjoint ext)
    (m : v ∈ us) {j} (pv : Ptr dst v j) :
    v.addr ≠ i ∧ v.cache ≠ i ∧ v.node ≠ i ∧ j ≠ i := by
  rw [guardChange,ite_eq_right (by decide),(post.plan edit).side] at change
  obtain ⟨patch,g',idx,e,_,step,dis,cells,eq,oldOff,ready,ends⟩ := change
  have outside {j} (mj : j ∈ patch) : archiveOff x root j := by
    have fresh : j ∈ ext := by
      rw [eq,←Finmap.mem_keys,Passage.complete_keys,spliced,linked_keys,Finmap.mem_keys]
      exact Finmap.mem_union.mpr (.inl mj)
    have miss (n : Legacy x root j) : False := by
      have mem : j ∈ base := by rw [←Finmap.mem_keys,live.graph.cover,List.mem_toFinset];exact n.mem
      have all : j ∈ owned ∪ beforeHeap := by
        rw [←Finmap.mem_keys,post.domain,ov.keys,Finmap.mem_keys]
        exact live.placed.old mem
      exact (Finmap.mem_union.mp all).elim (fun m => sep _ m fresh) (oldOff _ mj)
    exact ⟨fun n => miss (.inl n),fun n => miss (.inr n)⟩
  obtain ⟨⟨_,cache,_⟩,rec_,⟨⟨_,lk,ptr,_⟩,rd⟩,_⟩ := ready.assets _ m
  have same : dst.lookup v.addr = ext.lookup v.addr := by
    have mi := Finmap.mem_of_lookup_eq_some lk
    apply log.read live.graph (outside mi)
    rintro _ ⟨u,mu,⟨tag,_⟩|⟨tag,_⟩⟩
    · exact dis _ mi (tag.symm ▸ post.lane_live live ov step (node_key mu))
    exact dis _ mi (tag.symm ▸ post.incident_live live ov step mu)
  have stable : StableFields (patch ∪ stripped mk idx g') ext := by
    rw [eq,spliced];exact stable_link.trans (repair_stable _ _ _ _ _)
  obtain ⟨_,look,six,_⟩ := stable _ _ (TieBookWrapper.leftRead lk)
  rw [pv.eq (j:=rec_.addr) ⟨_,same.trans look,six.trans ptr⟩]
  exact ⟨a.separate (outside (Finmap.mem_of_lookup_eq_some lk)),
    a.separate (outside (Finmap.mem_of_lookup_eq_some cache)),
    a.separate (outside (ready.tagged.mem m)),a.separate (outside (Finmap.mem_of_lookup_eq_some rd))⟩

theorem Legacy.index (a : Legacy job.x root i)
    (actual : Start.Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (loc : Located job tab) (mv : v ∈ job.data.all) :
    v.addr ≠ i ∧ v.cache ≠ i ∧ v.node ≠ i ∧ (tab v).addr ≠ i := by
  obtain ⟨_,_,edited,_⟩ := actual
  obtain ⟨_,prev,_,_,_,_,live,ov,guard,_,log⟩ := edited.audit
  obtain ⟨_,_,post,change⟩ := guard.slab
  have pv := ptr_of_located loc mv
  have oldV (u : Loc) (mu : u ∈ job.x.all) (alive : flip = true ∨ u ≠ job.a.pivot)
      (pu : u.addr = v.addr) (pc : u.cache = v.cache) (pn : u.node = v.node) :
      v.addr ≠ i ∧ v.cache ≠ i ∧ v.node ≠ i ∧ (tab v).addr ≠ i := by
    rw [pv.eq (kept_ptr post change live ov log edit mu alive pu),←pu,←pc,←pn]
    exact ⟨a.separate (archiveOff.old live.graph (List.mem_append_left _ (loc_key mu))),
      a.separate (archiveOff.old live.graph (List.mem_append_left _ (cache_key mu))),
      a.separate (archiveOff.old live.graph (List.mem_append_left _ (node_key mu))),
      fun e => index_off live mu (e.symm ▸ a.mem)⟩
  obtain ⟨d,md⟩ := side_of_all mv
  obtain ⟨pre,tail,span,now⟩ := job.post.model.span
  have mp : job.a.pivot ∈ job.x.lane b := by simp [span]
  by_cases hit : d = b
  · subst d
    by_cases fresh : v ∈ job.vs
    · cases flip with
      | true =>
        rw [guardChange,ite_eq_left rfl] at change
        obtain ⟨_,_,_,_,_,eq,_⟩ := change
        rw [eq] at fresh
        obtain rfl := List.mem_singleton.mp fresh
        exact oldV _ (inAll mp) (.inl rfl) rfl rfl rfl
      | false =>
        exact a.packet post change live ov log edit (fun i a b =>
          guard.split.sep i a (Finmap.mem_union.mpr (.inl b))) fresh pv
    have n : v ∈ (pre ++ [job.lo]) ++ job.hi :: tail := by
      simp [now] at md; simp;tauto
    have t := mem_remaining.mp (outside_span live.graph span n)
    exact oldV v t.1 (.inr t.2) rfl rfl rfl
  have other : d = !b := by cases b <;> cases d <;> first | rfl | contradiction
  rw [other,job.post.model.other,←other] at md
  refine oldV v (inAll md) (.inr ?_) rfl rfl rfl
  rintro rfl
  exact hit ((lane_side live.graph md).symm.trans (lane_side live.graph mp))

end Indexing

end DCH.Unified.Merger.PhysMergerFinal.Finish
