module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.NormalizeFeeds
import Mathlib.Tactic

/-! The work buffer is linear in the owned rows, independently of the external heap. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
namespace Normal
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open CertRefine hiding Program Mem Row
open FingerTree24Mut (Step)
open SplitterFast TwoPhaseEngine Fusion
open DCH.Unified.JoinDelete
open scoped Classical

variable {s t : State} {f g h : Heap} {z y : SiteData} {p q r : Word}
  {xs ys zs : List SiteData}
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

open FingerTree24Mut FingerTree24 Splitter Splitter.ClosedTree

theorem shape_size {p : ℕ} {is : List Item}
    (shape : OpenShape r is p h) : is.length ≤ h.keys.card := by
  cases shape with
  | empty => simp
  | live live =>
    obtain ⟨_,t,_,rfl,nd,_,keys,_⟩ := live
    rw [keys,List.toFinset_card_of_nodup nd]
    simp [NTree.allAddrs,NTree.allItemAddrs]

theorem tree_size {p : ℕ} {es : Entries} {c : ProtectedColoring es.length}
    (tree : fastSplitter.closed r es c p h) : es.length ≤ h.keys.card := by
  rcases tree with ⟨_,eq,_⟩|⟨_,j,v,a,⟨i,_,off,rfl⟩,body⟩
  · simp [eq]
  rw [FingerTree24Mut.keys_insert_card_of_notMem _ (fun m => off (Finmap.mem_keys.mp m))]
  cases j
  · obtain ⟨_,_,_,eq,shape,_⟩ := body
    rw [←size_eq eq]
    exact (shape_size shape).trans (Nat.le_succ _)
  obtain ⟨_,_,_,_,_,_,_,layout,eq,_⟩ := body
  rw [←size_eq eq,List.length_append,List.length_append,layout.pkt.card,FingerTree24Mut.rows_union_card layout.dis]
  have := shape_size layout.root
  have := shape_size layout.side.shape
  omega

theorem room_le (clean : ∀ z ∈ zs, Clean h z) :
    room zs ≤ 2*(zs.flatMap SiteData.ids).length := by
  induction zs with
  | nil => simp [room]
  | cons z zs ih =>
    obtain ⟨_,tree⟩ := (clean z List.mem_cons_self).suspended.2
    have := tree_size tree
    have := ih (fun _ m => clean _ (.tail _ m))
    rw [show room (z::zs) = extra z + room zs by simp [room],List.flatMap_cons,
      List.length_append,site_parts,List.length_cons,List.length_append,Finset.length_toList,extra]
    omega

theorem space {sta edit : List SiteData}
    (kept : Publish.Retained s g f sta) (closed : ClosedFeed g s edit) :
    room sta + room edit + 2*f.keys.card ≤ 2*s.size := by
  obtain ⟨o,sp,nd,keys,clean,_⟩ := kept.combine closed
  have sz : s.size = ((sta ++ edit).flatMap SiteData.ids).length + f.keys.card :=
    (Region.of_split sp keys nd).cardinality
  have cap := room_le clean
  rw [show room (sta ++ edit) = room sta + room edit by simp [room]] at cap
  omega

end Normal
end DCH.Unified.Merger.PhysMergerFinal.Finish
