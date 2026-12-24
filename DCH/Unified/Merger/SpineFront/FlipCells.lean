module
public import DCH.Unified.Merger.SpineFront.SpliceRun
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open ArchivePath TaggedLane
open CutList Extract
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : ArchivePath.State}
  {x : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  (post : PostSlab root I J K G u b flip p xs h f s owned ext x a lo hi rows l r)


structure FlipCells (a : Anchors) (g : Heap) (loc cache node : Row) : Prop where
  locator : g.lookup a.pivot.addr = some loc
  cacheRead : g.lookup a.pivot.cache = some cache
  nodeRead : g.lookup a.pivot.node = some node
  link : loc 2 = .ptr a.pivot.cache
  search : loc 5 = .ptr a.pivot.node
  x : node 0 = .scalar a.pivot.point.pt.1
  y : node 1 = .scalar a.pivot.point.pt.2
  back : node 7 = .ptr a.pivot.addr
  distinct : a.pivot.cache ≠ a.pivot.node ∧ a.pivot.addr ≠ a.pivot.node ∧
    a.pivot.addr ≠ a.pivot.cache

theorem node_read {base g : Heap} {tab : IncidentTable} {v : Loc} {row : Row}
    (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h)
    (mv : v ∈ x.all) (lk : g.lookup v.node = some row) : h.lookup v.node = some row := by
  obtain ⟨q,rd,fields⟩ := ov.rows _ _ lk
  rw [rd]
  apply congrArg some
  funext j
  rcases fields j with same|⟨_,_,_,p,m,addr,_⟩
  · exact same
  have mem : p.addr ∈ area x := by
    simp only [schedule,List.mem_append,List.not_mem_nil,or_false] at m
    rcases m with m|m|m|m|m|m <;> exact job_area _ _ m
  rw [addr] at mem
  have nd := live.graph.unique
  simp only [Data.ids,List.nodup_cons,List.nodup_append] at nd
  rcases List.mem_append.mp mem with m|m
  · rcases List.mem_append.mp m with m|m
    · exact (nd.2.1.1.2.2 _ (List.mem_append_right _ m) _ (List.mem_map_of_mem mv) rfl).elim
    exact (nd.2.1.2.2 _ (node_key mv) _ m rfl).elim
  exact (nd.2.2.2 _ (List.mem_append_left _ (node_key mv)) _ m rfl).elim

include post
theorem PostSlab.tagged (d : Bool) : Tagged ext (x.lane d) (x.jump d) := by
  obtain ⟨_,_,_,live,ov⟩ := post.input
  refine ⟨(live.graph.lanes d).tagged.toLayout,?_⟩
  intro i hi
  obtain ⟨q,m,e⟩ := List.mem_map.mp (node_mem (x:=x) (b:=d) hi)
  have mem := inAll m
  have old := (live.graph.lanes d).tagged.nodeRow i hi
  change _ = addr x d i at e
  change Finmap.lookup (addr x d i) _ = _ at old ⊢
  rw [←e] at old ⊢
  exact (post.keep _ (List.mem_append_left _ (node_key mem))).trans (node_read live ov mem (ViewPlacement.internal live.graph live.placed (.inl (List.mem_map_of_mem mem)) old))

theorem PostSlab.flip_cells : ∃ l c n, FlipCells a ext l c n := by
  obtain ⟨_,_,_,live,ov⟩ := post.input
  obtain ⟨pre,tail,span⟩ := post.near.span
  have keep : DroppedCut root x b ∅ ext ext := .inl ⟨rfl,rfl⟩
  obtain ⟨⟨_,loc,ptr,search,_⟩,cache,_,_,distinct,_⟩ := post.pivot_cells live ov keep
  obtain ⟨_,lk⟩ := Finmap.mem_iff.mp cache
  obtain ⟨_,_,_,_,rd⟩ := TaggedLane.read (post.tagged b)
    (show x.lane b = (pre ++ [lo]) ++ a.pivot :: hi :: tail by simp [span])
  exact ⟨_,_,_,loc,lk,rd,ptr,search,rfl,rfl,rfl,distinct⟩

end DCH.Unified.Merger.SpineFront
