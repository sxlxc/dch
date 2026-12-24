module
public import DCH.Unified.Merger.SpineFront.LocatorInput
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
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

include post change live ov
theorem PostSlab.current_links (edit : PerturbedEdit I K b p xs J G flip)
    (model : Forecast x data I J K G b flip a lo hi xs vs) (d : Bool) :
    DLinks dst ((data.lane d).map Loc.addr) := by
  obtain ⟨pre,tail,span,now⟩ := model.span
  have mp : a.pivot ∈ x.lane b := by simp [span]
  have other (ne : d ≠ b) : data.lane d = x.lane d := by
    rw [show d = !b by cases d <;> cases b <;> first | rfl | contradiction,model.other]
  obtain ⟨nd,path⟩ := old_links live ov d
  unfold guardChange at change
  cases flip
  · rw [ite_eq_right (by decide),(post.plan edit).side] at change
    obtain ⟨patch,z,idx,e,_,step,dis,cells,rfl,_,ready,ends⟩ := change
    have join := post.join step cells dis ready ends
    apply DLinks.repair
    have old (v) (m : v ∈ remaining x a.pivot) :
        (patch ∪ stripped a idx z).lookup v.addr = h.lookup v.addr ∧ v.addr ∉ patch := by
      have mem := join.old.stored.loc m
      simp only [stripped,Anchors.rest,Finmap.mem_erase] at mem
      have off := fun hit => dis _ hit mem.2.2.2.2
      rw [Finmap.lookup_union_right off,stripped,Anchors.rest,Finmap.lookup_erase_ne mem.1,
        Finmap.lookup_erase_ne mem.2.1,Finmap.lookup_erase_ne mem.2.2.1,
        Finmap.lookup_erase_ne mem.2.2.2.1,post.lane_read live step (loc_key (mem_remaining.mp m).1)]
      exact ⟨rfl,off⟩
    by_cases ne : d = b
    · subst d
      have split : x.lane b = (pre ++ [lo]) ++ a.pivot :: hi :: tail := by simp [span]
      rw [split,List.map_append,List.map_append,List.map_singleton,List.map_cons,List.map_cons]
        at nd path
      rw [now,List.map_append,List.map_append,List.map_append,List.map_singleton,List.map_cons]
      unfold spliced
      apply path.replace nd
      · intro i m prev next c
        rw [←List.map_cons,←List.map_singleton,←List.map_append,←List.map_append] at m
        obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
        have rem := outside_span live.graph span mv
        exact (c.move (old v rem).1).existing ends (old v rem).2
          (join.old.apart _ join.right _ rem).symm
      apply ready.pointers.links.patch ready.pointers.unique ends
      · intro i m j n
        obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
        obtain ⟨w,mw,rfl⟩ := List.mem_map.mp n
        exact (ready.separate _ mw _ mv).symm
      intro i m
      obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
      have mem := ready.assets.loc mv
      exact ⟨(join.new_away mem join.left).1,join.new_away mem join.right⟩
    rw [other ne]
    apply path.move
    intro i m
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
    have diff (w) (mw : w ∈ x.lane b) : v ≠ w := by
      rintro rfl;exact ne ((lane_side live.graph mv).symm.trans (lane_side live.graph mw))
    have rem := mem_remaining.mpr ⟨inAll mv,diff _ mp⟩
    have avoid (w) (mw : w ∈ x.lane b) : Avoids v.addr (pins w) :=
      ⟨((live.graph.separate (inAll mv) (inAll mw)).2 (diff _ mw)).1,
        (node_apart live.graph (inAll mv) (inAll mw)).1⟩
    rw [spliced,join.ends.away (avoid lo (by simp [span])) (avoid hi (by simp [span]))
      (fun _ n => join.old_away (join.old.stored.loc rem) n)]
    exact (old _ rem).1
  rw [ite_eq_left rfl] at change
  obtain ⟨_,_,_,_,rd,rfl,drop,rfl⟩ := change
  have eq : (data.lane d).map Loc.addr = (x.lane d).map Loc.addr := by
    by_cases ne : d = b
    · subst d;simp [now,span];rfl
    rw [other ne]
  rw [eq]
  apply DLinks.repair
  intro u i w e
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp (show i ∈ (x.lane d).map Loc.addr by simp [e])
  have c := (path u _ w e).move (post.keep _ (List.mem_append_left _ (loc_key (inAll mv))))
  have stable := drop.lane_lookup live.graph (loc_key (inAll mv))
  by_cases hit : v = a.pivot
  · subst v
    obtain ⟨_,lk,n,pr⟩ := c
    cases Option.some.inj (lk.symm.trans rd.locator)
    exact ⟨_,stable.trans (Finmap.lookup_insert _),n,pr⟩
  apply c.move
  rw [stable,lowered,flipHeap,Finmap.lookup_insert_of_ne _ ((live.graph.separate (inAll mv) (inAll mp)).2 hit).1,
    Finmap.lookup_insert_of_ne _ (node_apart live.graph (inAll mv) (inAll mp)).1,
    Finmap.lookup_insert_of_ne _ (live.graph.separate (inAll mv) (inAll mp)).1]

end DCH.Unified.Merger.SpineFront
