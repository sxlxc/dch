module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Unanchored
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutLinksReady
public import DCH.Unified.Merger.SpineFront.PassageIsolated
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Spare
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


def At (h : Heap) (v : Loc) := ∃ row, h.lookup v.cache = some row ∧ row 9 = .nil

theorem previous (m : v ∈ x.all) (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h) :
    At h v := by
  obtain ⟨row,lk,fields⟩ := ov.rows _ _ (live.placed.cache _ (List.mem_toFinset.mpr m))
  refine ⟨row,lk,?_⟩
  rcases fields 9 with eq|⟨_,_,_,p,mp,addr,hit⟩
  · exact eq
  have no (d : Bool) (u : p ∈ (jobs x d .cut).map Phase.cut.patch) : False := by
    obtain ⟨_,n,rfl⟩ := List.mem_map.mp u
    obtain ⟨c,mc,rfl⟩ := List.mem_map.mp n
    have mem : v.cache ∈ cutKeys x := List.mem_flatMap.mpr
      ⟨_,Cut.both mc,List.mem_cons.mpr (.inl addr.symm)⟩
    exact (List.nodup_append.mp (List.nodup_append.mp
      (List.nodup_cons.mp live.graph.unique).2).1).2.2 _ (cache_key m) _ mem rfl
  simp only [schedule,List.mem_append,List.not_mem_nil,or_false] at mp
  rcases mp with mp|mp|mp|mp|mp|mp
  all_goals try exact (no _ mp).elim
  all_goals
    obtain ⟨⟨_,j⟩,_,rfl⟩ := List.mem_map.mp mp
    cases j <;> simp +decide [Phase.patch] at hit

theorem repair (ok : At g v) (a p c : Loc) (vs : List Loc)
    (off : a.shortcut ≠ some v.cache) (extra : p.shortcut ≠ some v.cache) :
    At (Passage.complete g a p c vs) v := by
  obtain ⟨_,lk,field⟩ := ok
  unfold At
  rw [Passage.complete,Passage.patch_ne extra]
  unfold repaired retarget
  obtain ⟨_,rd,u⟩ := read_update lk (guardTarget p c) 8 (.ptr (westGuard a c vs).cache)
  rw [updField_lookup_ne _ _ (fun e => off (guardTarget_eq_some.mp e).2)]
  exact ⟨_,rd,(by rw [u,ite_eq_right (by simp +decide)];exact field)⟩

include post change live ov log in
theorem fresh (safe : lo.shortcut ≠ some v.cache) (edit : PerturbedEdit I K b p xs J G flip)
    (off : archiveOff x root v.cache) (m : v ∈ vs) :
    At k v := by
  have mp := anchor_lane post.near (show a.pivot ∈ [lo,a.pivot,hi] by simp)
  have side := lane_side live.graph mp
  unfold guardChange at change
  cases flip
  · rw [ite_eq_right (by decide),side] at change
    obtain ⟨patch,z,idx,e,_,step,dis,cells,rfl,df,ready,ends⟩ := change
    have join := post.join step cells dis ready ends
    have carry {i} (mi : i ∈ patch) (safe : archiveOff x root i) :
        k.lookup i = (Passage.complete (spliced patch a idx z lo hi e) lo a.pivot hi vs).lookup i := by
      apply log.read live.graph safe
      rintro _ ⟨u,mu,⟨rfl,_⟩|⟨rfl,_⟩⟩
      · exact dis _ mi (post.lane_live live ov step (node_key mu))
      exact dis _ mi (post.incident_live live ov step mu)
    obtain ⟨_,_,lk⟩ := ready.pointers.info v m
    have mc := Finmap.mem_of_lookup_eq_some lk
    unfold At
    rw [carry mc off]
    apply repair _ _ _ _ _ safe (post.pivot_new df mc)
    refine ⟨cacheRow v,?_,rfl⟩
    rw [spliced,join.ends.away (join.new_away mc join.left) (join.new_away mc join.right)
      (ready.avoid m)]
    exact TieBookWrapper.leftRead lk
  rw [ite_eq_left rfl] at change
  obtain ⟨_,_,_,u',rd,rfl,drop,rfl⟩ := change
  obtain rfl := List.mem_singleton.mp m
  unfold At
  rw [log.read live.graph off
    (fun _ hit => (writes_off live hit).2.2.1 (List.mem_map_of_mem (a:=a.pivot) (inAll mp)))]
  obtain ⟨_,lk,field⟩ := previous (inAll mp) live ov
  cases Option.some.inj (rd.cacheRead.symm.trans ((post.exterior.cache _ (inAll mp)).trans lk))
  have avoid := post.pivot_old (cache_key (inAll mp))
  apply repair _ _ _ _ _ safe avoid
  refine ⟨demotedCache _,?_,by simpa +decide [demotedCache] using field⟩
  change u'.lookup a.pivot.cache = _
  rw [drop.lane_lookup live.graph (cache_key (inAll mp)),lowered,flipHeap,
    Finmap.lookup_insert_of_ne _ rd.distinct.2.2.symm,
    Finmap.lookup_insert_of_ne _ rd.distinct.1,Finmap.lookup_insert]

variable {u' : Name} {t y : FrontMem}

theorem exterior (safe : lo.shortcut ≠ some v.cache)
    (out : Edited root I J K G u u' b flip p xs h f t y owned ext x data a lo hi rows l r vs)
    (edit : PerturbedEdit I K b p xs J G flip) {d : Bool} (mv : v ∈ data.lane d) :
    At ext v := by
  obtain ⟨_,_,_,_,_,_,live,ov,guard,_,log⟩ := out.audit
  obtain ⟨_,_,post,change⟩ := guard.slab
  by_cases m : v ∈ vs
  · exact fresh post change live ov log safe edit (guard.locations edit mv).1 m
  obtain ⟨pre,tail,span,now⟩ := guard.model.span
  have old (m : v ∈ x.all) (ne : v ≠ a.pivot) : At ext v := by
    unfold At
    rw [out.cache v m ne]
    exact previous m live ov
  by_cases e : d = b
  · subst d
    have rem : v ∈ (pre ++ [lo]) ++ hi :: tail := by simp [now] at mv;simp;tauto
    exact old (mem_remaining.mp (outside_span live.graph span rem)).1
      (mem_remaining.mp (outside_span live.graph span rem)).2
  have other : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
  rw [other,guard.model.other,←other] at mv
  apply old (inAll mv)
  rintro rfl
  exact e ((lane_side live.graph mv).symm.trans (lane_side live.graph (b:=b) (by simp [span])))

theorem after_front {s out : Start.Memory}
    {job : Start.Work root I J K G u b flip p xs h f s out}
    (built : Start.Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (mv : v ∈ job.data.all) : At job.ext v := by
  have actual := built
  obtain ⟨d,md⟩ : ∃ d, v ∈ job.data.lane d :=
    (List.mem_append.mp mv).elim (fun z => ⟨false,z⟩) (fun z => ⟨true,z⟩)
  have safe : job.lo.shortcut ≠ some v.cache := by
    obtain ⟨_,_,_,now⟩ := job.post.model.span
    intro eq
    obtain ⟨c,mc,addr⟩ := job.post.targets b job.lo (by simp [now]) _ eq
    obtain ⟨q,mq,ad,_⟩ := job.post.model.cuts _ _ mc
    exact (Retiring.locator_off (Retiring.surviving_shadow actual edit b) md
      (List.Subset.refl _)).2 (List.mem_flatMap.mpr ⟨q,mq,List.mem_cons.mpr (.inl (addr.symm.trans ad))⟩)
  obtain ⟨raw,_,audit,lanes,_⟩ := built
  rw [lanes] at md
  exact exterior safe audit edit md

end DCH.Unified.Merger.PhysMergerFinal.Finish.Spare
