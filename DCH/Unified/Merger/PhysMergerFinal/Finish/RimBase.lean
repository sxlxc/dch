module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Unanchored
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutLinksReady
public import DCH.Unified.Merger.SpineFront.PassageIsolated
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.RimBase
open SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open ArchivePath TaggedLane Crossing Sweep CutList Extract
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : Machine}
  {x data : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  (post : PostSlab root I J K G u b flip p xs h f (low s) owned ext x a lo hi rows l r)
  {dst : Heap} {vs : List Loc}
  (change : guardChange x a lo hi flip xs ext dst root vs)
  {base g : Heap} {tab : IncidentTable} (live : ViewGraph x root base g tab)
  (ov : SpineOverlay x g h) {v : Loc}
  {k : Heap} {ws : Port → Word}
  (log : StageLog x root lo a.pivot hi flip tab ws dst k (ids rows))



def Safe (lo hi v : Loc) := lo.shortcut ≠ some v.addr ∧ hi.shortcut ≠ some v.addr

def At (x : Data) (i : ℕ) (flip : Bool) (h : Heap) (v : Loc) :=
  (v.addr = i → flip = true) ∧
  (v.addr ≠ i → ∃ row, h.lookup v.addr = some row ∧ x.hullLinks v (row 8) (row 9))

namespace At
variable {i : ℕ} {e : Option Endpoints}

theorem move (md : At x i flip h v) (same : k.lookup v.addr = h.lookup v.addr) :
    At x i flip k v := by
  unfold At
  rw [same];exact md

theorem write (md : At x i flip h v) (o : Option ℕ) (j : Fin 10) (w : Word)
    (ok : j ≠ 8 ∧ j ≠ 9) : At x i flip (updField h o j w) v := by
  refine ⟨md.1,fun n => ?_⟩
  obtain ⟨_,lk,old⟩ := md.2 n
  obtain ⟨_,rd,fields⟩ := read_update lk o j w
  exact ⟨_,rd,by simp [fields,ok.1.symm,ok.2.symm,old]⟩

theorem pair (md : At x i flip h v) (a b : Pair) : At x i flip (joinPair h a b) v := by
  unfold joinPair
  exact (((md.write _ _ _ (by decide)).write _ _ _ (by decide)).write _ _ _ (by decide)).write _ _ _ (by decide)

theorem link (md : At x i flip h v) {a b : Loc} (c : Caps vs e)
    (_l : v.addr ≠ a.node) (_off : ∀ w ∈ vs, v.addr ≠ w.node) :
    At x i flip (linked h (pins a) (pins b) e) v := by
  cases e with
  | none => exact md.pair _ _
  | some e =>
    obtain ⟨_,⟨w,m,eq⟩,_⟩ := c
    rw [linked,eq]
    exact (md.pair _ _).pair _ _

theorem repair (safe : Safe lo hi v) (md : At x i flip h v) (pivot : Loc) (vs : List Loc)
    (off : pivot.shortcut ≠ some v.addr) :
    At x i flip (Passage.complete h lo pivot hi vs) v := by
  apply md.move
  rw [Passage.complete,Passage.patch_ne off,repaired,retarget,updField_lookup_ne _ _ (fun eq => safe.1 (guardTarget_eq_some.mp eq).2),
    updField_lookup_ne _ _ (fun eq => safe.2 (guardTarget_eq_some.mp eq).2)]
end At

include post live ov in
theorem previous {d} (m : v ∈ x.lane d) (ne : v ≠ a.pivot) : At x (u p) flip ext v := by
  have all := inAll m
  have mp := inAll (anchor_lane post.near (show a.pivot ∈ [lo,a.pivot,hi] by simp))
  refine ⟨fun eq => ((live.graph.separate all mp).2 ne).1 (eq.trans post.pivot.symm) |>.elim,fun _ => ?_⟩
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  obtain ⟨_,_,_,_,_,links,lk⟩ := (live.graph.lanes d).cells _ hi
  exact ⟨_,(post.keep _ (List.mem_append_left _ (loc_key all))).trans
    (view_read live ov all (live.placed.loc _ (List.mem_toFinset.mpr all) _ lk)),links⟩

include post live ov change log
theorem old (edit : PerturbedEdit I K b p xs J G flip) {d}
    (m : v ∈ x.lane d) (ne : v ≠ a.pivot) (safe : Safe lo hi v) : At x (u p) flip k v := by
  have mv := inAll m
  have md := previous post live ov m ne
  apply At.move (h:=dst) _ (log.read live.graph
    (archiveOff.old live.graph (List.mem_append_left _ (loc_key mv)))
    (fun _ hit => (writes_off live hit).2.2.2 (List.mem_map_of_mem mv)))
  unfold guardChange at change
  cases flip
  · rw [ite_eq_right (by decide),(post.plan edit).side] at change
    obtain ⟨patch,z,idx,e,_,step,dis,cells,rfl,_,ready,ends⟩ := change
    have join := post.join step cells dis ready ends
    have rem := mem_remaining.mpr ⟨mv,ne⟩
    have mem := join.old.stored.loc rem
    apply At.repair safe _ _ _ (post.pivot_old (loc_key mv))
    apply At.link _ join.ends (join.old.apart _ join.left _ rem).symm
      (fun _ n => (join.old_away mem n).2)
    apply md.move
    simp only [stripped,Anchors.rest,Finmap.mem_erase] at mem
    rw [Finmap.lookup_union_right (fun hit => dis _ hit mem.2.2.2.2),
      stripped,Anchors.rest,Finmap.lookup_erase_ne mem.1,Finmap.lookup_erase_ne mem.2.1,
      Finmap.lookup_erase_ne mem.2.2.1,Finmap.lookup_erase_ne mem.2.2.2.1,
      post.lane_read live step (loc_key mv),post.keep _ (List.mem_append_left _ (loc_key mv))]
  rw [ite_eq_left rfl] at change
  obtain ⟨_,_,_,_,_,_,drop,rfl⟩ := change
  have mp := inAll (anchor_lane post.near (show a.pivot ∈ [lo,a.pivot,hi] by simp))
  apply At.repair safe _ _ _ (post.pivot_old (loc_key mv))
  apply md.move
  rw [drop.lane_lookup live.graph (loc_key mv),lowered,flipHeap,Finmap.lookup_insert_of_ne _ ((live.graph.separate mv mp).2 ne).1,
    Finmap.lookup_insert_of_ne _ (node_apart live.graph mv mp).1,
    Finmap.lookup_insert_of_ne _ (live.graph.separate mv mp).1]


theorem fresh (safe : Safe lo hi v)
    (off : archiveOff x root v.addr) (m : v ∈ vs) :
    At x (u p) flip k v := by
  have mp := anchor_lane post.near (show a.pivot ∈ [lo,a.pivot,hi] by simp)
  have side := lane_side live.graph mp
  unfold guardChange at change
  cases flip
  · rw [ite_eq_right (by decide),side] at change
    obtain ⟨patch,z,idx,e,_,step,dis,cells,rfl,df,ready,ends⟩ := change
    have join := post.join step cells dis ready ends
    have mem := ready.assets.loc m
    apply At.move _ (log.read live.graph off ?_)
    · apply At.repair safe _ _ _ (post.pivot_new df mem)
      apply At.link _ join.ends (join.new_away mem join.left).2
        (fun w n => (ready.separate w n v m).symm)
      obtain ⟨_,lk,left,right⟩ := ready.pointers.blank v m
      have apart (q : Loc) (n : q ∈ x.all) : v.addr ≠ q.addr := by
        intro e
        exact dis _ mem (e.symm ▸ post.lane_live live ov step (loc_key n))
      refine ⟨fun e => (apart _ (inAll mp) (e.trans post.pivot.symm)).elim,
        fun _ => ⟨_,TieBookWrapper.leftRead lk,?_⟩⟩
      have free : v.addr ∉ x.hull.map Loc.addr := by
        intro hit
        obtain ⟨q,n,e⟩ := List.mem_map.mp hit
        exact apart _ (live.graph.hull n) e.symm
      rw [Data.hullLinks,ite_eq_right free];exact ⟨left,right⟩
    rintro _ ⟨u,mu,⟨eq,_⟩|⟨eq,_⟩⟩
    · exact dis _ (eq ▸ mem) (post.lane_live live ov step (node_key mu))
    exact dis _ (eq ▸ mem) (post.incident_live live ov step mu)
  rw [ite_eq_left rfl] at change
  obtain ⟨_,_,_,_,_,rfl,_,_⟩ := change
  obtain rfl := List.mem_singleton.mp m
  exact ⟨fun _ => rfl,fun n => (n post.pivot).elim⟩

variable {u' : Name} {t y : FrontMem}

omit post change live ov log in
theorem exterior (safe : Safe lo hi v)
    (out : Edited root I J K G u u' b flip p xs h f t y owned ext x data a lo hi rows l r vs)
    (edit : PerturbedEdit I K b p xs J G flip) {d : Bool} (mv : v ∈ data.lane d) :
    At x (u p) flip ext v := by
  obtain ⟨_,_,_,_,_,_,live,ov,guard,_,log⟩ := out.audit
  obtain ⟨_,_,post,change⟩ := guard.slab
  by_cases m : v ∈ vs
  · exact fresh post change live ov log safe (guard.locations edit mv).2.1 m
  obtain ⟨pre,tail,span,now⟩ := guard.model.span

  by_cases e : d = b
  · subst d
    have rem : v ∈ (pre ++ [lo]) ++ hi :: tail := by simp [now] at mv;simp;tauto
    exact old post change live ov log edit (d:=b) (by simp [span];simp at rem;tauto)
      (mem_remaining.mp (outside_span live.graph span rem)).2 safe
  have other : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
  rw [other,guard.model.other,←other] at mv
  refine old post change live ov log edit mv ?_ safe
  rintro rfl
  exact e ((lane_side live.graph mv).symm.trans (lane_side live.graph (b:=b) (by simp [span])))

omit post change live ov log in
theorem after_front {s out : Start.Memory}
    {job : Start.Work root I J K G u b flip p xs h f s out}
    (built : Start.Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (mv : v ∈ job.data.all) : At job.x (u p) flip job.ext v := by
  have actual := built
  obtain ⟨d,md⟩ : ∃ d, v ∈ job.data.lane d :=
    (List.mem_append.mp mv).elim (fun z => ⟨false,z⟩) (fun z => ⟨true,z⟩)
  have safe : Safe job.lo job.hi v := by
    unfold Safe
    obtain ⟨_,_,_,now⟩ := job.post.model.span
    have off (z) (m : z ∈ job.data.lane b) : z.shortcut ≠ some v.addr := by
      intro eq
      obtain ⟨c,mc,addr⟩ := job.post.targets b z m _ eq
      obtain ⟨q,mq,ad,_⟩ := job.post.model.cuts _ _ mc
      exact (Retiring.locator_off (Retiring.surviving_shadow actual edit b) md
        (List.Subset.refl _)).1 (List.mem_flatMap.mpr ⟨q,mq,List.mem_cons.mpr (.inl (addr.symm.trans ad))⟩)
    exact ⟨off _ (by simp [now]),off _ (by simp [now])⟩
  obtain ⟨raw,_,audit,lanes,_⟩ := built
  rw [lanes] at md
  exact exterior safe audit edit md

end DCH.Unified.Merger.PhysMergerFinal.Finish.RimBase
