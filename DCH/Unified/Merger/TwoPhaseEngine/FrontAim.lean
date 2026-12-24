module
public import DCH.Unified.Merger.TwoPhaseEngine.ReverseAim
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open PerturbCmp Overlay Set Filter ColumnRay SymbolicApply
open TieBookWrapper (Heap Name)
open scoped Classical

namespace Refine
variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {x : Data} {b : Bool}
  {c : PointCertificate S T H} {l r : ColumnRay.Shot} {j : Job S T H}
  {f g : Heap} {s t : State} {w : Word} {i n : ℕ}

theorem Fork.signs (fork : Fork s t j w g n i l r) (src : Source x b τ s j w g n)
    {q : PayloadQuery j.state j.a j.d} (free : q.colors.Uncolored (i+1))
    (sub : j.z.inner ⊆ x.lane b) (pin : PinnedLane x f b)
    (setup : Wing.Setup x (!b) τ f c l true)
    (all : ∀ a ∈ x.lane b, ∀ z ∈ x.lane (!b), Exact.XSign true (Exact.point a) τ z) :
    ∀ z ∈ x.lane (!b), Exact.XSign true (Exact.point (l.bound true).vertex) τ z := by
  obtain ⟨_,_,_,br,_⟩ := fork
  obtain ⟨_,hi,cache,_⟩ := br.geometry free src.rows src.points
  have hit : TaggedPointRow f (l.bound true).vertex.cache (l.bound true).vertex.point := by
    rw [setup.pivot];exact setup.ca
  rw [cache] at hit
  have eq := Scan.cache_eq (pin.caches _ (sub (List.getElem_mem hi))) hit
  intro z m
  simpa only [Exact.XSign,Exact.point,Loc.eval,eq] using all _ (sub (List.getElem_mem hi)) _ m

end Refine

variable {r : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f owned ext : Heap}
  {s t : SpineFront.FrontMem} {a : Anchors} {x data : Data} {lo hi : Loc}
  {rows : List (Bool × SiteData)} {l right : List ℕ} {vs : List Loc}
  (post : SpineFront.PostFront r I J K G u u' b flip p xs h f s t owned ext x data
    a lo hi rows l right vs)

open Refine
include post
/-- All sign tests are fixed before dispatch. The pivot cache is taken
from the actual split, including when several ranks are eligible. -/
theorem reverse_aim_of_front (change : PerturbedEdit I K b p xs J G flip)
    (chords : Chords x (!b)) :
    ∀ᶠ τ in levels,
      let S := ((painted τ J G).side b).toFinset
      let T := ((painted τ J G).side (!b)).toFinset
      let H := x.family τ (!b)
      ∀ (base : Heap), CertRefine.Seed.Contains ext base →
      ∀ (j : Refine.Job S T H) (start end_ : State) w g n i l r (c : PointCertificate S T H)
        (q : PayloadQuery j.state j.a j.d) (free : q.colors.Uncolored (i+1)),
        Source data b τ start j w g n → Fork start end_ j w g n i l r →
        j.z.inner ⊆ data.lane b → Fits j c i free.real.2 →
        RoofSite S T (discretize T H) H j.a.point.1 j.d.point.1 →
        ∀ (a : Loc), a ∈ data.lane (!b) → l.l = .ptr a.addr →
        a.eval τ ∈ ClippedChain T H → (a.eval τ).1 ≤ c.origin.1 →
        ∀ (v : ColumnRay.Window), v.all ⊆ data.lane (!b) →
        Adjacent (ClippedChain T H) (v.l.eval τ) (v.r.eval τ) →
        (v.l.eval τ).1 ≤ c.origin.1 → c.origin.1 < (v.r.eval τ).1 →
        ∀ ls rs lo hi, Wing.ThroughPair data (!b) τ base end_.heap c l r v ls rs lo hi →
        Refine.Aim data (!b) τ c end_.heap l r (shotFuel T H (a.eval τ) c) lo hi := by
  filter_upwards [reverse_path_of_front post change chords,Wing.pivot_signs (data.lane b) (data.lane (!b)),
    post.model.exact,TieBookWrapper.padded change.pivot.2.2.2 G] with τ paths signs exact_ legal
  intro S T H base inc j start end_ w g n i left right c q free src fork sub fit roof a ma cur
    visible west v slice edge low high ls rs lo hi pair
  obtain ⟨loc,inv,mem,path⟩ := paths base inc
  have pin := front_pinned post inc
  have cover : ∀ z ∈ v.all, z.eval τ ∈ UpperChain T := by
    intro z m
    rw [←legal.legal.side_canonical (!b),←(exact_ (!b)).2.1]
    exact List.mem_map_of_mem (slice m)
  exact Refine.Aim.of_pinned fit roof (pin _) path inv mem
    (fork.signs src free sub (pin _) pair.left signs) ma cur visible west cover
    ⟨slice (by simp [Window.all,ColumnRay.Window.left]),slice (by simp [Window.all,ColumnRay.Window.right])⟩
    edge ⟨pair.sorted,low,high⟩ pair

end DCH.Unified.Merger.TwoPhaseEngine
