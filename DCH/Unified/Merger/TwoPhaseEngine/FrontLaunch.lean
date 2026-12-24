module
public import DCH.Unified.Merger.TwoPhaseEngine.ForkLaunch
public import DCH.Unified.Merger.TwoPhaseEngine.FrontJobs
public import DCH.Unified.Merger.TwoPhaseEngine.FrontAim
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open TieBookWrapper (Heap Name)
open PerturbCmp Overlay Filter CutList ColumnRay DisjointCoreTwoPhase
open scoped Classical

variable {r : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f owned ext : Heap}
  {s t : SpineFront.FrontMem} {a : Anchors} {x data : Data} {lo hi : Loc}
  {rows : List (Bool × SiteData)} {l right : List ℕ} {vs : List Loc}
  (post : SpineFront.PostFront r I J K G u u' b flip p xs h f s t owned ext x data
    a lo hi rows l right vs)

include post

open CertRefine Fusion Refine MergerBands MergerCharges ArchiveWindow Second

/-- The edited lanes and the actual split determine both partial rays,
the clipped bracket and the two starting words before any ray traversal. -/
theorem reverse_launch_of_front (change : PerturbedEdit I K b p xs J G flip) (legal : J.Legal) (chords : Chords x (!b)) :
    ∀ᶠ τ in levels,
      let S := ((painted τ J G).side b).toFinset
      let T := ((painted τ J G).side (!b)).toFinset
      let H := x.family τ (!b)
      ∀ (base : Heap), Seed.Contains ext base →
      ∀ m L start (j : Refine.Job S T H) js done fuel,
        LiveJobs data b τ ext base m (discretize T H) L start (j::js) done fuel →
      ∀ w g n end_ i l r (c : PointCertificate S T H)
        (q : PayloadQuery j.state j.a j.d) (free : q.colors.Uncolored (i+1)),
        Source data b τ start j w g n → Fork start end_ j w g n i l r →
        Fits j c i free.real.2 →
        ∃ v p d, Launch data (!b) τ (g.erase j.z.addr) end_.heap c l r v p d ∧
        ∀ (a : Loc), a ∈ data.lane (!b) → l.l = .ptr a.addr →
          a.eval τ ∈ ClippedChain T H → (a.eval τ).1 ≤ c.origin.1 →
        ∀ ls rs lo hi,
          Wing.Route data (!b) τ (g.erase j.z.addr) c (Wing.full l) true p v.left ls lo →
          Wing.Route data (!b) τ (g.erase j.z.addr) c (Wing.full r) false d v.right rs hi →
          Refine.Aim data (!b) τ c end_.heap l r (shotFuel T H (a.eval τ) c) lo hi := by
  filter_upwards [front_access post legal,reverse_path_of_front post change chords,
    reverse_aim_of_front post change chords] with τ access paths aim
  intro S T H base inc m L start j js done fuel live w g n end_ i l r c q free src fork fit
  obtain ⟨loc,_,mem,path⟩ := paths ext (fun _ _ rd => rd)
  obtain ⟨v,p,d,launch⟩ := live.launch inc (access _) (access _) path mem fork free fit
  refine ⟨_,_,_,launch,?_⟩
  intro a ma ptr clip low ls rs lo hi left_ right_
  obtain ⟨⟨layout,_,pos,pending,_⟩,_⟩ := live
  have sub : Seed.Contains ext (g.erase j.z.addr) :=
    fun _ _ rd => fork.interior layout _ _ (inc _ _ rd)
  exact aim _ sub _ _ _ _ _ _ _ _ _ _ _ free src fork
    (pending _ List.mem_cons_self).lane.subset fit (pos _ List.mem_cons_self).1
    a ma ptr clip low v launch.slice launch.edge launch.bracket.left launch.bracket.right
    ls rs lo hi (launch.pair _ _ _ _ left_ right_)

end DCH.Unified.Merger.TwoPhaseEngine
