module
public import DCH.Unified.Merger.SpineFront.OldIndex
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
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : Machine}
  {x : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  (post : PostSlab root I J K G u b flip p xs h f (low s) owned ext x a lo hi rows l r)

variable {dst : Heap} {vs : List Loc}
  (change : guardChange x a lo hi flip xs ext dst root vs)
variable {base g : Heap} {tab : IncidentTable} (live : ViewGraph x root base g tab)
  (ov : SpineOverlay x g h) {v : Loc}
include post live ov change
theorem PostSlab.current_index (edit : PerturbedEdit I K b p xs J G flip)
    (mv : v ∈ x.all) (alive : flip = true ∨ v ≠ a.pivot) :
    ViewIndex dst (revised x a lo hi v) (tab v) (MaskedAt x h (revised x a lo hi v)) := by
  have rec_ := post.record_after change live ov edit mv alive
  have via := post.via change live ov edit mv
    (alive.imp_right (fun ne => mt (nodeInj live.graph mv
      (inAll (anchor_lane post.near (show a.pivot ∈ [lo,a.pivot,hi] by simp)))).mp ne))
  obtain ⟨row,rd,inc⟩ := via.loc
  refine ⟨?_,rec_⟩
  have off : v.addr ∉ cutKeys x := fun m =>
    (List.nodup_append.mp (List.nodup_append.mp (List.nodup_cons.mp
      live.graph.unique).2).1).2.2 _ (loc_key mv) _ m rfl
  unfold guardChange at change
  cases flip
  · rw [ite_eq_right (by decide),(post.plan edit).side] at change
    obtain ⟨patch,k,idx,e,_,step,dis,cells,rfl,_,ready,ends⟩ := change
    have ne := alive.resolve_left (by decide)
    obtain ⟨_,_,⟨_,lk,_,cut⟩,_⟩ := (post.join step cells dis ready ends).live
      (.inl (mem_remaining.mpr ⟨mv,ne⟩))
    rw [revised,ite_eq_right ne]
    rw [post.repair_read live off] at rd
    cases Option.some.inj (lk.symm.trans rd)
    exact ⟨_,(post.repair_read live off _ _).trans lk,inc,cut⟩
  rw [ite_eq_left rfl] at change
  obtain ⟨l₀,c,n,_,read,_,drop,rfl⟩ := change
  have saved := drop.lane_lookup live.graph (loc_key mv)
  rw [post.repair_read live off,saved] at rd
  unfold revised
  by_cases eq : v = a.pivot
  · rw [ite_eq_left eq]
    subst v
    obtain ⟨_,lk,_,cut⟩ := flip_access (x:=x) (lo:=lo) (hi:=hi) read
    cases Option.some.inj (lk.symm.trans rd)
    exact ⟨_,(post.repair_read live off _ _).trans (saved.trans lk),inc,.inl cut⟩
  · have ne := eq
    rw [ite_eq_right ne]
    have mp := inAll (anchor_lane post.near (show a.pivot ∈ [lo,a.pivot,hi] by simp))
    obtain ⟨_,lk,key,cut⟩ := (post.indexed live ov mv).loc
    refine ⟨_,?_,key,cut⟩
    rw [post.repair_read live off,saved,lowered,flipHeap,
      Finmap.lookup_insert_of_ne _ ((live.graph.separate mv mp).2 ne).1,
      Finmap.lookup_insert_of_ne _ (node_apart live.graph mv mp).1,
      Finmap.lookup_insert_of_ne _ (live.graph.separate mv mp).1,lk]

end DCH.Unified.Merger.SpineFront
