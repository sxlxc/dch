module
public import DCH.Unified.Merger.SpineFront.Footprint
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open ArchivePath TaggedLane Crossing
open CutList Extract
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s t : FrontMem}
  {x data : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  {vs : List Loc}
  (out : Edited root I J K G u u' b flip p xs h f s t owned ext x data a lo hi rows l r vs)
include out
theorem Edited.residents (edit : PerturbedEdit I K b p xs J G flip)
    (d) (z) (mz : z ∈ outerSites x lo a.pivot hi (ids rows) d) : ClosedSite x ext z := by
  obtain ⟨_,_,_,_,_,_,guard,snap,bl,wash,log,_,_,_,live,_,_⟩ := out.trace
  obtain ⟨_,before,post,change⟩ := guard.slab
  obtain ⟨_,_,div⟩ := post.detached
  obtain ⟨_,tr,er⟩ := log.trace
  obtain ⟨m,keep⟩ := List.mem_filter.mp mz
  have off := of_decide_eq_true keep
  have safe (o) (own : o ∈ z.owner) (mo : o ∈ damageOwners x lo a.pivot hi) : False :=
    off (.inl (ownerSites_iff.mpr ⟨_,both_mem m,_,own,mo,rfl⟩))
  have rest : z ∈ remainder x (rows.map Prod.snd) :=
    List.mem_filter.mpr ⟨both_mem m,decide_eq_true (fun hit => off (.inr hit))⟩
  have cl := div.rest _ rest
  have fixed (i) (mem : i ∈ contentKeys z) {q} (rd : before.lookup i = some q) :
      ext.lookup i = some q := by
    have key : i ∈ z.ids := (split_keys z).mem_iff.mpr (List.mem_append_right _ mem)
    have hit : i ∈ x.both.flatMap SiteData.ids := List.mem_flatMap.mpr ⟨_,both_mem m,key⟩
    have ne : i ≠ root := fun e =>
      (List.nodup_cons.mp live.graph.unique).1 (List.mem_append_right _ (e ▸ hit))
    have no : i ∉ both (outside (archives x) (ids rows)) := by
      intro n
      obtain ⟨b,mb⟩ := member_iff.mp n
      exact (content_off live.graph (List.mem_flatMap.mpr ⟨_,both_mem m,mem⟩)).2.2
        (member_iff.mpr ⟨b,((Extract.exterior ..).mp mb).1⟩)
    obtain ⟨_,lk,_,_,same⟩ := post.carry change edit (.inr hit) rd
    rw [er.other _ (snap.untouched live.graph (both_mem m) safe key),Finmap.lookup_insert_of_ne _ ne,
      tr.same _ no,wash _ (Sweep.noIndex live (.tail _ (List.mem_append_right _ hit))),
      bl.same (fun _ eff => (writes_off live (reaches live.graph eff)).1.2 hit),lk,same ne]
  have bound (a : BoundRec) (ma : a ∈ [z.lo,z.hi]) (st : a.stored x before) : a.stored x ext := by
    refine ⟨st.1,fixed _ ?_ st.2.1,?_⟩
    · simp at ma;rcases ma with rfl|rfl <;> simp [contentKeys]
    intro l ml
    obtain ⟨u,v,lk,more⟩ := st.2.2 _ ml
    refine ⟨u,v,fixed _ ?_ lk,more⟩
    change a.line = some l at ml
    simp at ma;rcases ma with rfl|rfl <;> simp [contentKeys,ml]
  refine ⟨cl.closed,cl.length,cl.tree,?_,bound _ (by simp) cl.lo,bound _ (by simp) cl.hi⟩
  intro i row rd
  exact fixed _ (List.mem_append_right _ (Finset.mem_toList.mpr (Finmap.mem_keys.mpr
    (Finmap.mem_of_lookup_eq_some rd)))) (cl.stored _ _ rd)

end DCH.Unified.Merger.SpineFront
