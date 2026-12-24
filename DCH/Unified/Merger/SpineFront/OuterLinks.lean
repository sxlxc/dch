module
public import DCH.Unified.Merger.SpineFront.EditedRun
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
open Set Historical Overlay

def OuterPins (τ : Params) (A : Inputs) (x : Data) (ext : Heap) (c : Columns) (p : Loc) :=
  ∀ d, ∀ P : History.Pair τ (A.side (!d)).toFinset (A.side d).toFinset
      (x.family τ d) (x.family τ (!d)) (History.plain x (!d)) (History.plain x d),
    ∀ v ∈ x.lane d, v ≠ p →
      v.eval τ ∈ ClippedChain (A.side d).toFinset (x.family τ d) →
      (v.eval τ).1 ∈ Icc P.e.point.1 P.f.point.1 →
      (v.eval τ).1 ∈ forwardZone (A.side (!d)).toFinset (A.side d).toFinset (x.family τ d) →
      ∃ e, P.archive.Landing (v.eval τ).1 e ∧ ∃ z ∈ spine x,
        c.lo z = e.point.1 ∧ (v.eval τ).1 < c.hi z ∧
          ∃ row, ext.lookup v.cache = some row ∧ row 8 = .ptr z.addr

def OuterOwners (τ : Params) (A : Inputs) (x : Data) (ext : Heap) (c : Columns) (lo p hi : Loc) :=
  ∀ s ∈ x.both, ∀ o ∈ s.owner, o ∉ damageOwners x lo p hi →
    ∃ e ∈ upperHull A.left.toFinset, e ∈ upperHull A.right.toFinset ∧
      e.1 ∈ Ioo (o.left.eval τ).1 (o.right.eval τ).1 ∧
      ∃ pre post, spine x = pre ++ post ∧
        (∀ z ∈ pre.getLast?, z ∈ History.plain x (!o.left.side) ∧
          z.hi.kind = .equality ∧ c.hi z = e.1) ∧
        (∀ z ∈ post.head?, z ∈ History.plain x o.left.side ∧
          z.lo.kind = .equality ∧ c.lo z = e.1) ∧
        ∃ row, ext.lookup o.addr = some row ∧ row 6 = optPtr (pre.getLast?.map SiteData.addr) ∧
          row 7 = optPtr (post.head?.map SiteData.addr)

include out
theorem Edited.links (edit : PerturbedEdit I K b p xs J G flip) :
    ∀ᶠ τ in levels, ∃ c, SpineCore.Geometry τ (painted τ I K) x h c ∧
      OuterPins τ (painted τ I K) x ext c a.pivot ∧
      OuterOwners τ (painted τ I K) x ext c lo a.pivot hi := by
  obtain ⟨_,_,_,_,_,_,guard,_⟩ := out.trace
  obtain ⟨_,_,post,_⟩ := guard.slab
  filter_upwards [post.witness] with τ wit
  obtain ⟨_,_,_,_,c,geo,_⟩ := wit
  refine ⟨_,geo,?_,?_⟩
  · intro d P v mv ne clip inside zone
    rw [out.cache _ (inAll mv) ne]
    exact geo.pins d P v mv (.inl clip) inside zone
  intro z mz o own safe
  rw [(out.outer edit).2 z mz o own safe]
  exact geo.owners z mz o own

end DCH.Unified.Merger.SpineFront
