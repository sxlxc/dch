module
public import DCH.Unified.Merger.SpineFront.RemainingIndex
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

variable {dst : Heap} {vs : List Loc}
  (change : guardChange x a lo hi flip xs ext dst root vs)
variable {base g : Heap} {tab : IncidentTable} (live : ViewGraph x root base g tab)
  (ov : SpineOverlay x g h) {v : Loc}

structure Via (h : Heap) (v : Loc) (i : ℕ) : Prop where
  node : ∃ q, h.lookup v.node = some q ∧ q 7 = .ptr v.addr
  loc : ∃ q, h.lookup v.addr = some q ∧ q 6 = .ptr i
  incident : i ∈ h

theorem Via.move {i} (old : Via g v i) (keep : StableFields g h) : Via h v i := by
  obtain ⟨⟨_,n,tag⟩,⟨_,l,idx⟩,mem⟩ := old
  obtain ⟨_,nr,_,ptr⟩ := keep _ _ n
  obtain ⟨_,lr,addr,_⟩ := keep _ _ l
  obtain ⟨_,rd⟩ := Finmap.mem_iff.mp mem
  obtain ⟨_,lk,_⟩ := keep _ _ rd
  exact ⟨⟨_,nr,ptr.trans tag⟩,⟨_,lr,addr.trans idx⟩,Finmap.mem_of_lookup_eq_some lk⟩

theorem repair_stable (g : Heap) (lo p hi : Loc) (vs : List Loc) :
    StableFields g (Passage.complete g lo p hi vs) := by
  intro i q lk
  unfold Passage.complete repaired retarget
  obtain ⟨_,rd,e⟩ := read_update lk (guardTarget p hi) 8 (.ptr (westGuard lo hi vs).cache)
  obtain ⟨_,out,f⟩ := read_update rd (guardTarget p lo) 9 (.ptr (eastGuard lo hi vs).cache)
  obtain ⟨_,seen,z,_⟩ := Passage.read out lo p hi vs
  exact ⟨_,seen,by simp +decide [z,e,f]⟩

include post
theorem PostSlab.node_seven (m : v ∈ x.all) : ∃ q, ext.lookup v.node = some q ∧ q 7 = .ptr v.addr := by
  obtain ⟨d,md⟩ : ∃ d, v ∈ x.lane d := (List.mem_append.mp m).elim
    (fun n => ⟨false,n⟩) (fun n => ⟨true,n⟩)
  obtain ⟨l,r,eq⟩ := List.append_of_mem md
  obtain ⟨_,_,_,_,lk⟩ := TaggedLane.read (post.tagged d) eq
  exact ⟨_,lk,rfl⟩

include live ov
theorem PostSlab.flip_via {l c n : Row} (rd : FlipCells a ext l c n)
    (m : v ∈ x.all) : Via (lowered ext x a lo hi l c n) v (tab v).addr := by
  obtain ⟨⟨q,lk,tag,_⟩,inc⟩ := post.indexed live ov m
  obtain ⟨w,nd,key⟩ := post.node_seven m
  have mp := inAll (anchor_lane post.near (show a.pivot ∈ [lo,a.pivot,hi] by simp))
  refine ⟨?_,?_,?_⟩
  · rw [lowered,flipHeap,Finmap.lookup_insert_of_ne _ (node_apart live.graph mp m).1.symm]
    by_cases e : v.node = a.pivot.node
    · rw [e,rd.nodeRead] at nd
      cases Option.some.inj nd
      rw [e,Finmap.lookup_insert];exact ⟨_,rfl,key⟩
    rw [Finmap.lookup_insert_of_ne _ e,Finmap.lookup_insert_of_ne _ (node_apart live.graph mp m).2.symm]
    exact ⟨_,nd,key⟩
  · by_cases e : v.addr = a.pivot.addr
    · rw [e,rd.locator] at lk
      cases Option.some.inj lk
      rw [lowered,flipHeap,e,Finmap.lookup_insert]
      exact ⟨_,rfl,tag⟩
    rw [lowered,flipHeap,Finmap.lookup_insert_of_ne _ e,Finmap.lookup_insert_of_ne _
      (node_apart live.graph m mp).1,Finmap.lookup_insert_of_ne _ (live.graph.separate m mp).1]
    exact ⟨_,lk,tag⟩
  rw [lowered,←Finmap.mem_keys,rd.keys,Finmap.mem_keys]
  exact Finmap.mem_of_lookup_eq_some inc

end DCH.Unified.Merger.SpineFront
