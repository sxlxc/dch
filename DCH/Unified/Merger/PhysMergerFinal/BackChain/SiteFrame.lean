module
public import DCH.Unified.Merger.PhysMergerFinal.BackChain.ReindexFrame
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Unified.JoinDelete DisjointCore
open DisjointCoreCreate Archive
open TieBookWrapper (Heap)
open PhysMergerFinal.BackChain
open scoped Classical

theorem Reindex.Path.frame {h g : Heap} {ss : List SiteData} {us : List Reindex.Update}
    (a : Reindex.Path h ss us) {xs : Finset ℕ} (keep : Agrees h g xs)
    (sub : Reindex.readRows ss us ⊆ xs) : Reindex.Path g ss us := by
  induction a generalizing g with
  | nil => exact .nil _
  | @cons h z ss lo hi us one two link tail ih =>
    have site : Reindex.siteRows z ⊆ xs := by
      intro i m
      apply sub
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨z,by simp,m⟩)
    have updates : Reindex.updateRows (lo ++ hi ++ us) ⊆ xs :=
      Finset.subset_union_right.trans sub
    have low : Reindex.updateRows lo ⊆ xs := by
      intro i m
      apply updates
      simp only [Reindex.updateRows,List.map_append,List.toFinset_append,Finset.mem_union] at m ⊢
      exact Or.inl (Or.inl m)
    have high : Reindex.updateRows hi ⊆ xs := by
      intro i m
      apply updates
      simp only [Reindex.updateRows,List.map_append,List.toFinset_append,Finset.mem_union] at m ⊢
      exact Or.inl (Or.inr m)
    have next := Reindex.apply_agrees (Reindex.apply_agrees keep lo) hi
    refine .cons (one.frame keep site low) (two.frame (Reindex.apply_agrees keep lo) site high)
      (next.read (site (by simp [Reindex.siteRows])) link) (ih next ?_)
    intro i m
    apply sub
    rcases Finset.mem_union.mp m with m|m
    · obtain ⟨v,vm,hit⟩ := Finset.mem_biUnion.mp m
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨v,by simp_all,hit⟩)
    · exact Finset.mem_union_right _ (by
        simp only [Reindex.updateRows,List.map_append,List.toFinset_append,Finset.mem_union] at m ⊢
        exact Or.inr m)

def Anchor.siteRows (z : SiteData) : Finset ℕ :=
  {z.addr,z.lo.addr,z.hi.addr} ∪
    ((z.lo.vertex :: z.hi.vertex :: z.inner.dropLast).flatMap fun v => [v.addr,v.cache]).toFinset

theorem Anchor.Path.frame {h g : Heap} {ss : List SiteData} (a : Anchor.Path h ss)
    {xs : Finset ℕ} (keep : Agrees h g xs)
    (sub : ss.toFinset.biUnion Anchor.siteRows ⊆ xs) : Anchor.Path g ss := by
  induction ss with
  | nil => trivial
  | cons z ss ih =>
    have sites : Anchor.siteRows z ⊆ xs := fun _ m =>
      sub (Finset.mem_biUnion.mpr ⟨z,by simp,m⟩)
    have one : z.addr ∈ xs := sites (by simp [Anchor.siteRows])
    have low : z.lo.addr ∈ xs := sites (by simp [Anchor.siteRows])
    have high : z.hi.addr ∈ xs := sites (by simp [Anchor.siteRows])
    have addr (v : Loc) (m : v ∈ z.lo.vertex :: z.hi.vertex :: z.inner.dropLast) : v.addr ∈ xs :=
      sites (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨v,m,by simp⟩)))
    have cache (v : Loc) (m : v ∈ z.lo.vertex :: z.hi.vertex :: z.inner.dropLast) : v.cache ∈ xs :=
      sites (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨v,m,by simp⟩)))
    obtain ⟨⟨row,links⟩,tail⟩ := a
    obtain ⟨ptr,read,tour⟩ := row.route
    have walk {a w vs} (go : Incident.Tour h a w vs) (off : ∀ v ∈ vs, v.addr ∈ xs) :
        Incident.Tour g a w vs := by
      induction go with
      | done => exact .done
      | step rd ne _ next =>
        exact .step (keep.read (off _ List.mem_cons_self) rd) ne
          (next (fun _ m => off _ (.tail _ m)))
    refine ⟨⟨⟨keep.read one row.next,keep.read one row.lo,keep.read one row.hi,keep.read one row.owner,
      keep.read low row.left,keep.read high row.right,
      Finmap.mem_keys.mpr (keep.mem (addr _ (by simp)) (Finmap.mem_keys.mp row.live)),
      ptr,keep.read (addr _ (by simp)) read,walk tour (fun v m => addr v (by simp [m]))⟩,?_⟩,ih tail ?_⟩
    · intro v m
      exact ⟨keep.read (addr v m) (links v m).1,keep.mem (cache v m) (links v m).2⟩
    · intro i m
      obtain ⟨v,vm,hit⟩ := Finset.mem_biUnion.mp m
      exact sub (Finset.mem_biUnion.mpr ⟨v,by simp_all,hit⟩)

def Segment.readRows (z : Segment) : Finset ℕ :=
  Reindex.readRows z.fresh z.updates ∪ z.fresh.toFinset.biUnion Anchor.siteRows ∪
    (z.root :: (z.ends.pre.toList ++ z.ends.post.toList ++ z.ends.first.toList ++ z.ends.last.toList)).toFinset

theorem Segment.Ready.frame_preserve {z : Segment} {h g : Heap} (a : z.Ready h)
    (keep : Agrees h g z.readRows) : z.Ready g := by
  have ends : Agrees h g
      (z.root :: (z.ends.pre.toList ++ z.ends.post.toList ++ z.ends.first.toList ++ z.ends.last.toList)).toFinset :=
    keep.mono Finset.subset_union_right
  refine ⟨a.slots.frame keep (Finset.subset_union_left.trans Finset.subset_union_left),
    a.path.frame (Reindex.apply_agrees keep z.updates) (Finset.subset_union_right.trans Finset.subset_union_left),
    ⟨ends.live ?_ a.links.pre, ends.live ?_ a.links.post, ends.live ?_ a.links.first,
      ends.live ?_ a.links.last, Finmap.mem_keys.mpr (ends.mem (by simp [Segment.ends]) (Finmap.mem_keys.mp a.links.root))⟩⟩
  all_goals intro i m; simp_all

#print axioms Segment.Ready.frame_preserve

end DCH.Unified.Merger.DisjointCoreBack
