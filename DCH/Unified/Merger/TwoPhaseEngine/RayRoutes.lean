module
public import DCH.Unified.Merger.TwoPhaseEngine.RaySigns
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Wing
open PointerMachine DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open TieBookWrapper (Heap)
open PerturbCmp ColumnRay CertRefine Direct DisjointCoreTwoPhase.Scan
open scoped Classical

variable {S T : Finset Point} {G : Finset Shortcut} {c : PointCertificate S T G}
  {x : Data} {f : Heap} {sd back : Bool} {τ : Params} {j : ColumnRay.Shot}
  {v u : Loc} {pre us : List Loc}

open Refine

/-- Local routes for an arbitrary live reverse job. The only heap used
for the sign bounds is the unmodified exterior of the front pass. -/
theorem Profile.routes (p : Profile x (!sd) τ T G) (signs : FrameSigns f x (!sd) τ)
    (lane : LaneAccess x sd f τ S)
    (pins : ∀ h, Seed.Contains f h → PinnedLane x h (!sd))
    (explicit : ∀ h, Seed.Contains f h → PinnedLane.Explicit x h (!sd)) : Routes x sd τ f S T G := by
  intro s t j w g n i l r c q win a b pending _ fork free _ _ _ _ sub launch
  obtain ⟨left,right⟩ := fork.ends pending lane sub free
  have pin := pins _ sub
  obtain ⟨_,_,_,branch,_⟩ := fork
  obtain ⟨west,east⟩ := p.origins pin (explicit _ sub) launch.wings branch.sub launch.edge launch.start
  obtain ⟨lo,hi,_⟩ := List.pairwise_append.mp launch.bracket.sorted
  have col := And.intro launch.bracket.left launch.bracket.right.le
  have dl (u) (m : u ∈ win.left) : ahead true c.origin (u.eval τ) := by
    rcases List.mem_append.mp m with m|m
    · exact ((List.pairwise_append.mp lo).2.2 u m _ (List.mem_singleton_self _)).le.trans col.1
    rw [List.mem_singleton.mp m];exact col.1
  have dr (u) (m : u ∈ win.right) : ahead false c.origin (u.eval τ) := by
    rcases List.mem_cons.mp m with rfl|m
    · exact col.2
    exact col.2.trans ((List.pairwise_cons.mp hi).1 _ m).le
  obtain ⟨ls,outL,rayL,wallL⟩ := west.route p launch.west pin (explicit _ sub) (signs _ left) launch.edge col lo dl
  obtain ⟨rs,outR,rayR,wallR⟩ := east.route p launch.east pin (explicit _ sub) (signs _ right) launch.edge col hi dr
  exact ⟨ls,rs,outL,outR,rayL,rayR,wallL,wallR⟩

end DCH.Unified.Merger.TwoPhaseEngine.Wing
