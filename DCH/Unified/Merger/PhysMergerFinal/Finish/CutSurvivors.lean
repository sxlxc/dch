module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutAudit
import Mathlib.Tactic

/-! The shortcut rows and their header links after either type of edit,
including the pointer changes that bypass the obsolete shortcut. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore SpineFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open ArchivePath TaggedLane Crossing CutList Extract
namespace Retiring
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : ArchivePath.State}
  {x data : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  {vs : List Loc}
variable {base g k dst before rawHeap : Heap} {tab : IncidentTable} {ws : Port → Word}
  {mid : Machine} {d : Bool} {v z : Loc} {i : ℕ} {row : Row} {c : Cut}
  {gone : Finset Cut} {cs : List Cut}


set_option maxRecDepth 4096
set_option maxHeartbeats 800000
theorem patch_matches
    (post : PostSlab root I J K G u b false p xs h f (low mid) owned ext x a lo hi rows l r)
    {patch : Heap} {idx : IncidentRec} {m : Full} {e : Option Endpoints}
    (step : DroppedCut root x b (obsolete x b a lo hi false xs) ext dst)
    (cells : PivotCells a idx dst) (dis : patch.Disjoint dst)
    (ready : PacketReady x a lo hi xs patch vs m)
    (ends : Ends (mainBank (aux m)) patch (vs.map Loc.addr) (vs.map Loc.node) e) (d : Bool) :
    Matches dst (spliced patch a idx dst lo hi e) root
      (retainedCuts x b (obsolete x b a lo hi false xs) d) := by
  constructor
  · intro r rd
    obtain ⟨base,_,tab,live,ov⟩ := post.input
    have mp := inAll (anchor_lane post.near (show a.pivot ∈ [lo,a.pivot,hi] by simp))
    have sep := (List.nodup_cons.mp live.graph.unique).1
    have away {j} (m : j ∈ laneIds x) : root ≠ j := fun eq =>
      sep (List.mem_append_left _ (List.mem_append_left _ (eq.symm ▸ m)))
    have ni : root ≠ idx.addr := by
      rw [post.idx_addr step cells live ov]
      exact fun eq => live.placed.fresh _ (List.mem_toFinset.mpr mp)
        (eq ▸ Finmap.mem_of_lookup_eq_some live.graph.header)
    have avoid {z : Loc} (mz : z ∈ [lo,a.pivot,hi]) : Avoids root (pins z) :=
      ⟨away (loc_key (inAll (anchor_lane post.near mz))),
       away (node_key (inAll (anchor_lane post.near mz)))⟩
    have free : root ∉ patch := fun hit => dis _ hit (Finmap.mem_of_lookup_eq_some rd)
    have off (z) (mz : z ∈ vs) : Avoids root (pins z) :=
      avoid_live free ⟨ready.assets.loc mz,ready.tagged.mem mz⟩
    refine ⟨_,?_,fun _ _ => rfl⟩
    rw [spliced,(caps ends).away (avoid (z:=lo) (by simp)) (avoid (z:=hi) (by simp)) off,
      Finmap.lookup_union_right free,stripped,Anchors.rest,Finmap.lookup_erase_ne (away (loc_key mp)),
      Finmap.lookup_erase_ne (away (cache_key mp)),Finmap.lookup_erase_ne (away (node_key mp)),
      Finmap.lookup_erase_ne ni,rd]
  intro c mc r rd
  have key : c.addr ∈ cutKeys x :=
    List.mem_flatMap.mpr ⟨_,Cut.both (retained_mem.mp mc).1,List.mem_cons_self⟩
  exact ⟨_,(post.keep_pin step cells dis ready ends key (Finmap.mem_of_lookup_eq_some rd)).trans rd,
    fun _ _ => rfl⟩

theorem splice_shadow
    (post : PostSlab root I J K G u b flip p xs h f (low mid) owned ext x a lo hi rows l r)
    (edit : PerturbedEdit I K b p xs J G flip)
    (change : guardChange x a lo hi flip xs ext dst root vs) (d : Bool) :
    Shadow root d (retainedCuts x b (obsolete x b a lo hi flip xs) d) dst := by
  obtain ⟨_,_,_,live,ov⟩ := post.input
  unfold guardChange at change
  cases flip
  · rw [ite_eq_right (by decide),(post.plan edit).side] at change
    obtain ⟨_,_,_,_,_,step,dis,cells,rfl,_,ready,ends⟩ := change
    have one := dropped live.graph step (original post live ov d)
    exact (one.trans (patch_matches post step cells dis ready ends d)).trans (repaired_matches ..)
  rw [ite_eq_left rfl,(post.plan edit).side] at change
  obtain ⟨_,_,_,_,rd,_,step,rfl⟩ := change
  exact (dropped live.graph step (flipped post live ov rd d)).trans (repaired_matches ..)

theorem stage_matches (live : ViewGraph x root base g tab)
    (log : StageLog x root lo a.pivot hi flip tab ws dst k (ids rows))
    (d : Bool) (gone : Finset Cut) : Matches dst k root (retainedCuts x b gone d) := by
  constructor
  · obtain ⟨_,_,_,_,bl,wash,ret,_⟩ := log.events
    have no (j : Fin 10) : ¬ Writes x tab root j := fun hit =>
      (writes_off live hit).1.1 rfl
    have same := (wash.same _ (Sweep.noIndex live List.mem_cons_self)).trans
      (bl.same (fun _ hit => no _ (reaches live.graph hit)))
    intro r rd
    cases Option.some.inj (ret.original.symm.trans (same.trans rd))
    refine ⟨_,ret.rootRow,?_⟩
    intro j m
    fin_cases j <;> first | rfl | simp [heads] at m
  intro c mc
  have key : c.addr ∈ cutKeys x :=
    List.mem_flatMap.mpr ⟨_,Cut.both (retained_mem.mp mc).1,List.mem_cons_self⟩
  exact .of_eq (log.read live.graph (archiveOff.old live.graph (List.mem_append_right _ key))
    (fun _ hit => (writes_off live hit).2.1 key))

open Start
variable {src out : Memory} {job : Work root I J K G u b flip p xs h f src out}

def surviving (job : Work root I J K G u b flip p xs h f src out) (d : Bool) :=
  retainedCuts job.x b (obsolete job.x b job.a job.lo job.hi flip xs) d

theorem surviving_shadow (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip) (d : Bool) :
    Shadow root d (surviving job d) job.ext := by
  obtain ⟨_,_,trace,_⟩ := actual
  obtain ⟨_,_,_,_,_,_,live,_,guard,_,log⟩ := trace.audit
  obtain ⟨_,_,post,change⟩ := guard.slab
  exact (splice_shadow post edit change d).trans (stage_matches live log _ _)

theorem surviving_definitions (job : Work root I J K G u b flip p xs h f src out) (d : Bool) :
    DisjointCoreCreate.Cuts.Definitions job.ext (surviving job d) := by
  intro c mc
  have key := List.mem_map_of_mem (f:=fun c : Cut => (c.addr,c.left,c.right)) mc
  unfold surviving at key
  rw [←job.post.model.retained d] at key
  obtain ⟨z,mz,eq⟩ := List.mem_map.mp key
  have equal : z.left = c.left ∧ z.right = c.right := (Prod.mk.inj (Prod.mk.inj eq).2)
  rw [←equal.1,←equal.2]
  exact (job.post.pins d z mz).1

end Retiring
end DCH.Unified.Merger.PhysMergerFinal.Finish
