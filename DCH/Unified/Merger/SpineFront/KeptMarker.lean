module
public import DCH.Unified.Merger.SpineFront.LocatorStage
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
open Crossing Sweep
variable {k : Heap} {ws : Port → Word}
  (log : StageLog x root lo a.pivot hi flip tab ws dst k (ids rows))

namespace Marker
variable {i : ℕ}

theorem move (md : scalarTag h i) (same : k.lookup i = h.lookup i) :
    scalarTag k i := by
  rw [scalarTag,same];exact md

theorem write (md : scalarTag h i) (o : Option ℕ) (j : Fin 10) (w : Word)
    (ok : j ≠ 7) : scalarTag (updField h o j w) i := by
  obtain ⟨_,lk,tag⟩ := md
  obtain ⟨_,rd,fields⟩ := read_update lk o j w
  exact ⟨_,rd,by simp [fields,ok.symm,tag]⟩

theorem pair (md : scalarTag h i) {a : Pair} (b : Pair) (ne : i ≠ a.node) :
    scalarTag (joinPair h a b) i := by
  unfold joinPair
  apply write _ _ _ _ (by decide)
  apply move (write (write md (some a.loc) 1 (.ptr b.loc) (by decide))
    (some b.loc) 3 (.ptr a.loc) (by decide))
  exact updField_lookup_ne _ _ (mt Option.some.inj ne.symm)

theorem link (md : scalarTag h i) {a b : Loc} {e : Option Endpoints} (c : Caps vs e)
    (l : i ≠ a.node) (off : ∀ w ∈ vs, i ≠ w.node) :
    scalarTag (linked h (pins a) (pins b) e) i := by
  cases e with
  | none => exact pair md _ l
  | some e =>
    obtain ⟨_,⟨w,m,eq⟩,_⟩ := c
    rw [linked,eq]
    exact pair (pair md _ (a:=pins a) l) _ (off w m)

theorem repair (md : scalarTag dst i) (lo pivot hi : Loc) (vs : List Loc) :
    scalarTag (Passage.complete dst lo pivot hi vs) i := by
  unfold Passage.complete Passage.patch Passage.update repaired retarget
  exact write (write (write (write md _ 8 _ (by decide)) _ 9 _ (by decide)) _ 8 _ (by decide)) _ 9 _ (by decide)

end Marker

include post live change log
theorem PostSlab.old_marker (edit : PerturbedEdit I K b p xs J G flip) {d}
    (m : v ∈ x.lane d) (ne : v ≠ a.pivot) (mark : scalarTag h v.addr) : scalarTag k v.addr := by
  have mv := inAll m
  have md : scalarTag ext v.addr := by
    rw [scalarTag,post.keep _ (List.mem_append_left _ (loc_key mv))]
    exact mark
  apply Marker.move (h:=dst) _ (log.read live.graph
    (archiveOff.old live.graph (List.mem_append_left _ (loc_key mv)))
    (fun _ hit => (writes_off live hit).2.2.2 (List.mem_map_of_mem mv)))
  unfold guardChange at change
  cases flip
  · rw [ite_eq_right (by decide),(post.plan edit).side] at change
    obtain ⟨patch,z,idx,e,_,step,dis,cells,rfl,_,ready,ends⟩ := change
    have join := post.join step cells dis ready ends
    have rem := mem_remaining.mpr ⟨mv,ne⟩
    have mem := join.old.stored.loc rem
    apply Marker.repair
    apply Marker.link _ join.ends (join.old.apart _ join.left _ rem).symm
      (fun _ n => (join.old_away mem n).2)
    apply Marker.move md
    simp only [stripped,Anchors.rest,Finmap.mem_erase] at mem
    rw [Finmap.lookup_union_right (fun hit => dis _ hit mem.2.2.2.2),
      stripped,Anchors.rest,Finmap.lookup_erase_ne mem.1,Finmap.lookup_erase_ne mem.2.1,
      Finmap.lookup_erase_ne mem.2.2.1,Finmap.lookup_erase_ne mem.2.2.2.1,
      post.lane_read live step (loc_key mv),post.keep _ (List.mem_append_left _ (loc_key mv))]
  rw [ite_eq_left rfl] at change
  obtain ⟨_,_,_,_,_,_,drop,rfl⟩ := change
  have mp := inAll (anchor_lane post.near (show a.pivot ∈ [lo,a.pivot,hi] by simp))
  apply Marker.repair
  apply Marker.move md
  rw [drop.lane_lookup live.graph (loc_key mv),lowered,flipHeap,Finmap.lookup_insert_of_ne _ ((live.graph.separate mv mp).2 ne).1,
    Finmap.lookup_insert_of_ne _ (node_apart live.graph mv mp).1,
    Finmap.lookup_insert_of_ne _ (live.graph.separate mv mp).1]

end DCH.Unified.Merger.SpineFront
