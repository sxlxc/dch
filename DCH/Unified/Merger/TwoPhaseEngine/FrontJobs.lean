module
public import DCH.Unified.Merger.TwoPhaseEngine.LiveJobs
public import DCH.Unified.Merger.TwoPhaseEngine.FrontPath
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

theorem front_access (legal : J.Legal) :
    ∀ᶠ τ in levels, ∀ d, LaneAccess data d ext τ ((painted τ J G).side d).toFinset := by
  filter_upwards [post.model.exact,TieBookWrapper.padded legal G,
    eventually_all.mpr (fun d => Access.simultaneous ext (data.lane d))]
    with τ now pad all
  intro d
  have eq := (now d).2.1
  have inc : Seed.Contains ext ext := fun _ _ lk => lk
  exact ⟨⟨eq.trans (pad.legal.side_canonical d),congrArg List.toFinset eq⟩,
    front_pinned post inc d,front_cache post inc d,all d⟩

variable {τ : Params} {base rest : Heap} {start v : State} {regs : Fin R_win → Word}
  {tab : CandidateTable ((painted τ J G).side b).toFinset}
  {blocks : List (HeldSegment ((painted τ J G).side (!b)).toFinset (x.family τ (!b)) tab)}
  {ys zs : List SiteData} {history : Slab τ (frontSource post)}
  {raw : List (Bands τ (frontSource post))}


/-- Every initial job, including those behind the first nonempty tree,
is ready to be exposed by a subsequent pop. -/
theorem front_jobs {mode rel} (recorded : HistoryStack history raw)
    (stack : CoalescingStack mode base rel start.heap (saved start (arg 3)) raw.reverse zs blocks.reverse)
    (built : Constructed data b τ base zs blocks start regs v ys)
    (layout : Refine.Layout rest v (jobs blocks ys) []) (L : List Point) :
    LiveJobs data b τ ext rest (slotBound xs.length blocks.length)
      (discretize ((painted τ J G).side (!b)).toFinset (x.family τ (!b))) L
      v (jobs blocks ys) [] (bandVolume L raw) := by
  have chain := (history.chains b).order
  have space := built.space chain recorded.repaired recorded.packet stack
  have wide := recorded.repaired.widths stack
  have cuts := fun k m => (history.fr.rev k m).shrink history.fr.shrink Set.Subset.rfl
  have pin := front_pinned post (base:=ext) (fun _ _ lk => lk) (!b)
  refine ⟨⟨layout,?_,recorded.repaired.positive cuts stack built.1.models,
    built.pending chain wide,band_allowance stack built.1.models L⟩,space,
    built.resident pin (history.chains (!b)) wide⟩
  have := space.size layout
  unfold peak
  omega

end DCH.Unified.Merger.TwoPhaseEngine
