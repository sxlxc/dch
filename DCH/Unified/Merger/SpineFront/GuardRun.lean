module
public import DCH.Unified.Merger.SpineFront.GuardGap
public import DCH.Unified.Merger.SpineFront.TipNeighbors
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open CutList Extract
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : ArchivePath.State}
  {x : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  (post : PostSlab root I J K G u b flip p xs h f s owned ext x a lo hi rows l r)

variable {y : Data} {vs us : List Loc} {d : Bool} {c z : Cut} {v w : Loc}
  (out : Forecast x y I J K G b flip a lo hi xs vs)

def Covers (τ : Params) (lane : List Loc) (c : Cut) (l r : Loc) :=
  l ∈ lane ∧ r ∈ lane ∧ l.shortcut ≠ some c.addr ∧ r.shortcut ≠ some c.addr ∧
  ordered τ lane ∧ ∀ v ∈ lane, v.shortcut = some c.addr ↔
    abscissa τ v ∈ Set.Ioo (abscissa τ l) (abscissa τ r)

include post out
theorem Forecast.covers (edit : PerturbedEdit I K b p xs J G flip)
    (mc : c ∈ y.cuts d) (mz : z ∈ x.cuts d)
    (left : c.left = z.left) (right : c.right = z.right)
    (leftFence : ∀ᶠ τ in levels, ∀ k, z.symbolic.evalOption τ = some k →
      Fence τ k (y.lane d) (fallback a.pivot (westGuard lo hi vs) v) (· < ·))
    (rightFence : ∀ᶠ τ in levels, ∀ k, z.symbolic.evalOption τ = some k →
      Fence τ k (y.lane d) (fallback a.pivot (eastGuard lo hi vs) w) (· > ·))
    (west : let l := fallback a.pivot (westGuard lo hi vs) v
      l ∈ y.lane d ∧ l.shortcut ≠ some c.addr)
    (east : let r := fallback a.pivot (eastGuard lo hi vs) w
      r ∈ y.lane d ∧ r.shortcut ≠ some c.addr)
    (middle : ∀ᶠ τ in levels, ∃ q ∈ y.lane d, q.shortcut = some c.addr ∧
      abscissa τ (fallback a.pivot (westGuard lo hi vs) v) < abscissa τ q ∧
      abscissa τ q < abscissa τ (fallback a.pivot (eastGuard lo hi vs) w)) :
    ∀ᶠ τ in levels, Covers τ (y.lane d) c
      (fallback a.pivot (westGuard lo hi vs) v) (fallback a.pivot (eastGuard lo hi vs) w) := by
  filter_upwards [post.logical.cert,out.exact,TieBookWrapper.padded edit.pivot.2.2.2 G,
    leftFence,rightFence,middle] with τ cert spec pad lf rf mid
  obtain ⟨_,src,own⟩ := spec d
  obtain ⟨k,ev,_⟩ := cut_eval (cert.directions d) mz
  have eval : c.symbolic.evalOption τ = some k := by
    simpa only [Cut.symbolic,left,right] using ev
  have test (q) (m : q ∈ y.lane d) : q.shortcut = some c.addr ↔ high τ k q := by
    rw [own _ m c mc,Above,eval]
    simp [high,abscissa,Loc.eval]
  have vert (q) (m : q ∈ y.lane d) : q.eval τ ∈ upperVertices ((painted τ J G).side d).toFinset := by
    rw [←mem_upperChain,←pad.legal.side_canonical,←src];exact List.mem_map_of_mem m
  have inc := (BaseChain.of_canonical (pad.legal.side_canonical d)).increasing
  rw [←src,List.pairwise_map] at inc
  have off {q} (m : q ∈ y.lane d) (ne : q.shortcut ≠ some c.addr) : ¬ high τ k q :=
    fun h => ne ((test q m).mpr h)
  obtain ⟨q,mq,own,wl,wr⟩ := mid
  exact ⟨west.1,east.1,west.2,east.2,inc,fun u mu =>
    (test _ mu).trans (fence_interval vert west.1 east.1 (off west.1 west.2) (off east.1 east.2)
      ⟨_,mq,wl,wr,(test _ mq).mp own⟩ (lf k ev) (rf k ev) _ mu)⟩

end DCH.Unified.Merger.SpineFront
