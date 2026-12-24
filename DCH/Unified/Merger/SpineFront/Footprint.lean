module
public import DCH.Unified.Merger.SpineFront.FinalDomain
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
structure Footprint (root : ℕ) (x : Data) (lo hi : Loc) (a : Anchors) (b flip : Bool) (xs : List Point)
    (h f owned ext : Heap) : Prop where
  exact : ∃ base old tab, ∃ (before : Heap) (fresh : Finset ℕ),
    ViewGraph x root base old tab ∧ SpineOverlay x old h ∧
    (owned ∪ before).keys = h.keys ∧ owned.Disjoint before ∧
    fresh.card = (if flip then 0 else 4*xs.length) ∧ Disjoint fresh (h ∪ f).keys ∧
    ∀ i, i ∈ ext ↔ i ∈ fresh ∨ (i ∈ before ∧ i ∉ cutLoss (obsolete x b a lo hi flip xs) ∧
      i ∉ pivotLoss a flip tab ∧ ¬ownerLoss x lo a.pivot hi i)

include out
theorem Edited.footprint (edit : PerturbedEdit I K b p xs J G flip) :
    Footprint root x lo hi a b flip xs h f owned ext := by
  obtain ⟨_,_,_,_,_,_,live,ov,guard,snap,log⟩ := out.audit
  obtain ⟨_,before,post,change⟩ := guard.slab
  obtain ⟨fresh,len,dis,domain⟩ := post.domain_final change live ov log snap edit
  have sep := (rows_disjoint_union_right.mp post.split.sep).1
  refine ⟨_,_,_,_,fresh,live,ov,post.domain,sep,len,?_,domain⟩
  apply Finset.disjoint_left.mpr
  intro i m n
  have here := (domain i).mpr (.inl m)
  rcases Finmap.mem_union.mp (Finmap.mem_keys.mp n) with old|frame
  · rw [←Finmap.mem_keys,←post.domain,Finmap.mem_keys,Finmap.mem_union] at old
    exact old.elim (fun o => (rows_disjoint_union_right.mp out.split.sep).1 _ o here)
      (fun e => Finset.disjoint_left.mp dis m (Finmap.mem_keys.mpr e))
  exact out.disjoint i here frame

theorem Edited.slab : ∃ m before,
    PostSlab root I J K G u b flip p xs h f (low m) owned before x a lo hi rows l r := by
  obtain ⟨_,_,_,_,_,_,_,_,guard,_⟩ := out.audit
  obtain ⟨_,_,post,_⟩ := guard.slab
  exact ⟨_,_,post⟩

end DCH.Unified.Merger.SpineFront
