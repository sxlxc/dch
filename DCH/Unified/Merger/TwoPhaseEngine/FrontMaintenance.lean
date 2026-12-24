module
public import DCH.Unified.Merger.TwoPhaseEngine.FrontCursors
public import DCH.Unified.Merger.TwoPhaseEngine.FrontRoutes
public import DCH.Unified.Merger.TwoPhaseEngine.ReverseRayCount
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

/-- The frame, initialization and both continuation cases are uniform in
the number and sizes of the reverse blocks. -/
theorem Second.Constructed.maintains_of_routes (change : PerturbedEdit I K b p xs J G flip)
    (legal : J.Legal) (chords : Chords x (!b)) :
    ∀ᶠ τ in levels,
      let S := ((painted τ J G).side b).toFinset
      let T := ((painted τ J G).side (!b)).toFinset
      let H := x.family τ (!b)
      Routes data b τ ext S T H →
      ∀ {tab : CandidateTable S} {blocks : List (HeldSegment T H tab)}
        {ys zs base} {start : State} {regs v mode rel}
        {history : Slab τ (frontSource post)} {raw : List (Bands τ (frontSource post))},
        HistoryStack history raw →
        CoalescingStack mode base rel start.heap (saved start (arg 3)) raw.reverse zs blocks.reverse →
        Constructed data b τ base zs blocks start regs v ys →
        ∀ rest, Seed.Contains ext rest → Refine.Layout rest v (jobs blocks ys) [] →
        let m := slotBound xs.length blocks.length
        let fuel := reverseFuel raw blocks
        ∀ limit, peak rest m ≤ limit →
          ∃ P, Maintains data b τ rest limit P ∧ P v (jobs blocks ys) [] fuel := by
  filter_upwards [front_access post legal,reverse_path_of_front post change chords,
    reverse_cursors_of_front post change chords,Wing.pivot_signs (data.lane b) (data.lane (!b))]
    with τ access path cursors signs
  intro S T H routes tab blocks ys zs base start regs v mode rel history raw recorded stack built
    rest inc layout m fuel limit cap
  have live := front_jobs post recorded stack built layout (UpperChain T)
  have gp : GeneralPosition (S ∪ T : Finset Point) := by
    rw [Finset.union_comm];exact recorded.repaired.geometry.gp
  exact ⟨_,Funded.maintains inc cap (access _) (access _) gp recorded.repaired.geometry.dis.symm
    (fun _ sub => front_pinned post sub) path signs routes,_,live,cursors recorded stack built,
    reverseFuel_credit built.1.models⟩

/-- Every block list, including a nonempty reverse queue, has a maintained
physical invariant on a common tail of the perturbation levels. -/
theorem Second.Constructed.maintains (complete : SpineCore.Complete r h) (change : PerturbedEdit I K b p xs J G flip)
    (legal : J.Legal) (chords : Chords x (!b)) (ends : ClearEnds data (!b)) :
    ∀ᶠ τ in levels,
      let S := ((painted τ J G).side b).toFinset
      let T := ((painted τ J G).side (!b)).toFinset
      let H := x.family τ (!b)
      ∀ {tab : CandidateTable S} {blocks : List (HeldSegment T H tab)}
        {ys zs base} {start : State} {regs v mode rel}
        {history : Slab τ (frontSource post)} {raw : List (Bands τ (frontSource post))},
        HistoryStack history raw →
        CoalescingStack mode base rel start.heap (saved start (arg 3)) raw.reverse zs blocks.reverse →
        Constructed data b τ base zs blocks start regs v ys →
        ∀ rest, Seed.Contains ext rest → Refine.Layout rest v (jobs blocks ys) [] →
        let m := slotBound xs.length blocks.length
        let fuel := reverseFuel raw blocks
        ∀ limit, peak rest m ≤ limit →
          ∃ P, Maintains data b τ rest limit P ∧ P v (jobs blocks ys) [] fuel := by
  filter_upwards [Second.Constructed.maintains_of_routes post change legal chords,
    reverse_routes post complete change legal chords ends] with τ maintain routes
  exact maintain routes

end DCH.Unified.Merger.TwoPhaseEngine
