module
public import DCH.Unified.Merger.SpineFront.SearchFlip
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
  (out : OwnerEdit root I J K G u u' b flip p xs h f s t owned ext x data a lo hi rows l r vs)
include out
theorem OwnerEdit.tagged (edit : PerturbedEdit I K b p xs J G flip) (d : Bool) :
    ∃ j, Tagged ext (data.lane d) j := by
  obtain ⟨v,g,row,w,tab,y,guard,snap,bl,wash,log,regs,base,old,live,ov,idx⟩ := out.trace
  obtain ⟨mid,before,post,change⟩ := guard.slab
  have same : ∀ i, archiveOff x root i → OffIndex x tab i → ext.lookup i = w.lookup i :=
    fun i off no => (log.same i off.1 off.2).trans (wash _ no)
  cases flip
  · exact guard.deleteTagged live ov bl same post change snap edit d
  exact guard.flipTagged live ov bl same post change edit d

omit out in
theorem Crossing.Snapshot.untouched {ws : Port → Word} {base : Heap}
    (snap : Snapshot x lo a.pivot hi root ws) (graph : Graph x root base)
    {z} (mz : z ∈ x.both) (safe : ∀ o ∈ z.owner, o ∉ damageOwners x lo a.pivot hi)
    {i} (n : i ∈ z.ids) : ¬targets x (Crossing.slots.map ws) i := by
  rintro ⟨w,mw,hit,m⟩
  have eq : z = w := by
    by_contra ne
    exact (site_unique graph mz).2 w mw ne n m
  subst w
  obtain ⟨y,my,o,own,mo,e⟩ := ownerSites_iff.mp ((snap.image _).mp hit)
  have eq : z = y := by
    by_contra ne
    exact (site_unique graph mz).2 y my ne (show z.addr ∈ z.ids by simp [SiteData.ids])
      (by simp [e,SiteData.ids])
  exact safe o (eq.symm ▸ own) mo

end DCH.Unified.Merger.SpineFront
