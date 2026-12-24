module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutSurvivors
import Mathlib.Tactic

/-! The locator and node heads still refer to the first two boundary vertices after front editing. -/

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

def staticHead (j : Fin 10) : Prop := j.val < 4 ∨ j.val = 9

private theorem off_cut (graph : Graph x root base) (m : c ∈ x.cuts d) : root ∉ c.ids :=
  fun n => (List.nodup_cons.mp graph.unique).1 (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨_,Cut.both m,n⟩)))

private theorem drop_top (graph : Graph x root base) (step : DroppedCut root x b gone h g) :
    Fields h g root staticHead := by
  rcases step with ⟨_,rfl⟩|⟨c,pre,tail,span,_,rfl⟩
  · exact .of_eq rfl
  have miss : root ∉ (x.cuts b).map Cut.addr := by
    intro m
    obtain ⟨c,mc,e⟩ := List.mem_map.mp m
    exact off_cut graph mc (e ▸ List.mem_cons_self)
  have n := off_cut graph (c:=c) (d:=b) (by simp [span])
  simp [Cut.ids] at n
  rw [span,List.map_append,List.map_cons] at miss
  let pre' := (pre.map Cut.addr).getLast?
  let tail' := (tail.map Cut.addr).head?
  have same : (CutList.drop h root b pre c tail).lookup root =
      (bypassCut h root b pre' tail').lookup root := by
    rw [CutList.drop,unlinkedCut,erasedHead,Finmap.lookup_erase_ne n.2.2,
      Finmap.lookup_erase_ne n.2.1,Finmap.lookup_erase_ne n.1,
      updField_lookup_ne _ _ (fun e => miss (List.mem_append_right _ (.tail _ (List.mem_of_head? e))))]
  refine Fields.trans (g:=bypassCut h root b pre' tail') ?_ (Fields.of_eq same)
  cases e : pre' with
  | none => exact Fields.protected _ _ _ (by unfold staticHead;cases b <;> decide)
  | some i =>
    exact Fields.of_eq (updField_lookup_ne _ _ (fun r =>
      miss (List.mem_append_left _ (List.mem_of_getLast? (e.trans r)))))

private theorem patch_top
    (post : PostSlab root I J K G u b false p xs h f (low mid) owned ext x a lo hi rows l r)
    {patch : Heap} {idx : IncidentRec} {m : Full} {e : Option Endpoints}
    (step : DroppedCut root x b (obsolete x b a lo hi false xs) ext dst)
    (cells : PivotCells a idx dst) (dis : patch.Disjoint dst)
    (ready : PacketReady x a lo hi xs patch vs m)
    (ends : Ends (mainBank (aux m)) patch (vs.map Loc.addr) (vs.map Loc.node) e) :
    Fields dst (spliced patch a idx dst lo hi e) root staticHead := by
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

private theorem topped
    (post : PostSlab root I J K G u b flip p xs h f (low mid) owned ext x a lo hi rows l r)
    (src : Heap) : Fields src (Passage.complete src lo a.pivot hi vs) root staticHead := by
  obtain ⟨_,_,_,live,_⟩ := post.input
  have free {v : Loc} (mv : v ∈ [lo,a.pivot,hi]) : v.shortcut ≠ some root := by
    intro hit
    obtain ⟨c,mc,e⟩ := SpineCore.Init.Ends.target live.graph (anchor_lane post.near mv)
      hit
    exact off_cut live.graph mc (e ▸ List.mem_cons_self)
  apply Fields.of_eq
  rw [Passage.complete,Passage.patch_ne (free (v:=a.pivot) (by simp)),repaired,retarget,
    updField_lookup_ne _ _ (fun h => free (v:=lo) (by simp) (guardTarget_eq_some.mp h).2),
    updField_lookup_ne _ _ (fun h => free (v:=hi) (by simp) (guardTarget_eq_some.mp h).2)]

private theorem splice_top
    (post : PostSlab root I J K G u b flip p xs h f (low mid) owned ext x a lo hi rows l r)
    (edit : PerturbedEdit I K b p xs J G flip)
    (change : guardChange x a lo hi flip xs ext dst root vs) :
    Fields ext dst root staticHead := by
  obtain ⟨_,_,_,live,ov⟩ := post.input
  unfold guardChange at change
  cases flip
  · rw [ite_eq_right (by decide),(post.plan edit).side] at change
    obtain ⟨_,_,_,_,_,step,dis,cells,rfl,_,ready,ends⟩ := change
    exact ((drop_top live.graph step).trans (patch_top post step cells dis ready ends)).trans
      (topped post _)
  rw [ite_eq_left rfl,(post.plan edit).side] at change
  obtain ⟨_,_,_,_,rd,_,step,rfl⟩ := change
  refine (Fields.of_eq ?_).trans ((drop_top live.graph step).trans (topped post _))
  have off := (List.nodup_cons.mp live.graph.unique).1
  have mp := inAll (anchor_lane post.near (show a.pivot ∈ [lo,a.pivot,hi] by simp))
  have miss (i) (mem : i ∈ laneIds x) : root ≠ i := fun e =>
    off (List.mem_append_left _ (List.mem_append_left _ (e.symm ▸ mem)))
  rw [lowered,flipHeap,Finmap.lookup_insert_of_ne _ (miss _ (loc_key mp)),
    Finmap.lookup_insert_of_ne _ (miss _ (node_key mp)),
    Finmap.lookup_insert_of_ne _ (miss _ (cache_key mp))]

private theorem stage_top (live : ViewGraph x root base g tab)
    (log : StageLog x root lo a.pivot hi flip tab ws dst k (ids rows))
    : Fields dst k root staticHead := by
  · obtain ⟨_,_,_,_,bl,wash,ret,_⟩ := log.events
    have no (j : Fin 10) : ¬ Writes x tab root j := fun hit =>
      (writes_off live hit).1.1 rfl
    have same := (wash.same _ (Sweep.noIndex live List.mem_cons_self)).trans
      (bl.same (fun _ hit => no _ (reaches live.graph hit)))
    intro r rd
    cases Option.some.inj (ret.original.symm.trans (same.trans rd))
    refine ⟨_,ret.rootRow,?_⟩
    intro j m
    fin_cases j <;> first | rfl | simp [staticHead] at m

open Start
variable {src out : Memory} {job : Work root I J K G u b flip p xs h f src out}

theorem original_top (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip) :
    ∃ r, job.ext.lookup root = some r ∧ ∀ j, staticHead j → r j = headerRow job.x j := by
  obtain ⟨_,_,trace,_⟩ := actual
  obtain ⟨_,_,_,_,_,_,live,_,guard,_,log⟩ := trace.audit
  obtain ⟨_,_,post,change⟩ := guard.slab
  obtain ⟨r,lk,eq⟩ := ((splice_top post edit change).trans (stage_top live log)) _ post.exterior.header
  refine ⟨_,lk,fun j m => (eq j m).trans ?_⟩
  fin_cases j <;> first | rfl | simp [staticHead] at m

end Retiring

end DCH.Unified.Merger.PhysMergerFinal.Finish
