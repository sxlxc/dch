module
public import DCH.Unified.Merger.SpineFront.OuterLinks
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
def outerSites (x : Data) (lo p hi : Loc) (xs : List ℕ) (d : Bool) :=
  (x.archive d).filter fun z => decide (¬ Sweep.Want x lo p hi xs z.addr)

def publishData (x data : Data) (lo p hi : Loc) (xs : List ℕ)
    (jump : Bool → PointerBridgeSearch.Links) :=
  {data with archive := outerSites x lo p hi xs, jump := jump}

theorem pruned {ws} (snap : Snapshot x lo a.pivot hi root ws) :
    prune (outside (archives x) (ids rows)) (Crossing.slots.map ws) =
      fun d => (outerSites x lo a.pivot hi (ids rows) d).map SiteData.addr := by
  funext d
  unfold outerSites outside archives prune
  rw [List.filter_map,List.filter_map,List.filter_filter]
  apply congrArg (List.map SiteData.addr)
  apply List.filter_congr
  intro z _
  simp [Sweep.Want,words,List.mem_replicate,snap.image,Bool.and_comm]

def ExteriorArchives (data : Data) (ext : Heap) (root : ℕ) :=
  Chains ext (archives data) ∧ ∃ q, ext.lookup root = some q ∧
    q 4 = front (archives data false) ∧ q 5 = front (archives data true)

include out
theorem Edited.publish (edit : PerturbedEdit I K b p xs J G flip) :
    ∃ y : Data, y.lane = data.lane ∧ y.cuts = data.cuts ∧
      y.archive = outerSites x lo a.pivot hi (ids rows) ∧ ExteriorArchives y ext root ∧
      (∀ d, Tagged ext (y.lane d) (y.jump d)) ∧ Forecast x y I J K G b flip a lo hi xs vs := by
  choose jump tag using out.tagged edit
  obtain ⟨_,_,_,_,_,_,_,snap,_,_,log,_⟩ := out.trace
  have chain := log.chains
  have hd := log.rootRow
  rw [pruned snap] at chain hd
  refine ⟨publishData x data lo a.pivot hi (ids rows) jump,rfl,rfl,rfl,⟨chain,_,hd,rfl,rfl⟩,tag,
    out.model.span,out.model.other,out.model.src,out.model.cuts,out.model.retained,?_⟩
  filter_upwards [out.model.exact] with τ exact_
  intro d
  obtain ⟨geo,src,own⟩ := exact_ d
  exact ⟨⟨geo.valid,geo.exactFamily,geo.active,geo.apart,geo.owners,geo.region,geo.shrink⟩,src,own⟩

end DCH.Unified.Merger.SpineFront
