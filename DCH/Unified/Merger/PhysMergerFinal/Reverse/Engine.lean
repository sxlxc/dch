module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Initial
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion CertRefine ArchiveWindow
open DCH.Unified.JoinDelete Cleanup

open Launch (oldInner edited family)
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h₀ f₀ : Heap} {src out : Memory}
  {w : Work root I J K G u b flip p xs h₀ f₀ src out} {τ : Params}
  {tab : CandidateTable (edited w τ)} {h g f base : Heap} {v m : Word} {es : List Entry}


open Second Refine MergerCharges

abbrev RevFamily (w : Work root I J K G u b flip p xs h₀ f₀ src out) (τ : Params) :=
  w.x.family τ (!b)

abbrev roof (w : Work root I J K G u b flip p xs h₀ f₀ src out) (τ : Params) :=
  discretize (oldInner w τ) (RevFamily w τ)

structure Basis (w : Work root I J K G u b flip p xs h₀ f₀ src out) (τ : Params) : Prop where
  context : Reverse.Context w τ
  ready : ∀ d, LaneAccess w.data d w.ext τ ((painted τ J G).side d).toFinset
  paths : ∀ frame, Seed.Contains w.ext frame → ∃ loc : Point → Loc,
    (∀ v ∈ w.data.lane (!b), loc (v.eval τ) = v) ∧
    (∀ z ∈ ClippedChain (oldInner w τ) (RevFamily w τ), loc z ∈ w.data.lane (!b)) ∧
    Wing.Path true (oldInner w τ) (RevFamily w τ) τ frame loc
  signs : ∀ a ∈ w.data.lane b, ∀ z ∈ w.data.lane (!b), Exact.XSign true (Exact.point a) τ z

theorem basis (edit : PerturbedEdit I K b p xs J G flip) (legal : J.Legal)
    (chords : Chords w.x (!b)) :
    ∀ᶠ τ in levels, Basis w τ := by
  filter_upwards [context w legal,front_access w.post legal,
    reverse_path_of_front w.post edit chords,Wing.pivot_signs (w.data.lane b) (w.data.lane (!b))]
    with τ ctx lane path signs
  exact ⟨ctx,lane,path,signs⟩

structure Access (w : Work root I J K G u b flip p xs h₀ f₀ src out) (τ : Params) : Prop
    extends Basis w τ where
  routes : Routes w.data b τ w.ext (edited w τ) (oldInner w τ) (RevFamily w τ)

theorem access (complete : SpineCore.Complete root h₀) (edit : PerturbedEdit I K b p xs J G flip) (legal : J.Legal)
    (chords : Chords w.x (!b)) (ends : ClearEnds w.data (!b)) :
    ∀ᶠ τ in levels, Access w τ := by
  filter_upwards [context w legal,front_access w.post legal,
    reverse_path_of_front w.post edit chords,Wing.pivot_signs (w.data.lane b) (w.data.lane (!b)),
    reverse_routes w.post complete edit legal chords ends] with τ ctx lane path signs routes
  exact ⟨⟨ctx,lane,path,signs⟩,routes⟩

variable {s t : State} {ys zs : List SiteData} {raw : List (BandAt w τ)}
  {blocks : List (Block w τ tab)} {frame : Heap} {limit : ℕ}

theorem maintained (a : Access w τ) (inc : Seed.Contains w.ext frame)
    (rep : Repaired raw) (p : rep.Packet xs.length)
    (shape : Shape raw blocks) (built : Loaded w.data b τ base zs blocks s ys)
    (layout : Refine.Layout frame s (jobs blocks ys) [])
    (cap : peak frame (slotBound xs.length blocks.length) ≤ limit)
    (W : EdgeWindows (edited w τ) (roof w τ)) :
    ∃ P, Stable W w.data b τ frame limit P ∧ P s (jobs blocks ys) [] (reverseFuel raw blocks) := by
  obtain ⟨sl⟩ := a.context.1
  have gp : GeneralPosition (edited w τ ∪ oldInner w τ : Finset Point) := by
    rw [Finset.union_comm];exact rep.geometry.gp
  have cuts := fun k m => (sl.fr.rev k m).shrink sl.fr.shrink Set.Subset.rfl
  have pos := shape.positive rep cuts built.models
  have width := shape.widths rep
  have chain := (a.ready b).chain.order
  have space := built.space chain rep p shape
  have live : LiveJobs w.data b τ w.ext frame (slotBound xs.length blocks.length)
      (roof w τ) (UpperChain (oldInner w τ)) s (jobs blocks ys) []
      (bandVolume (UpperChain (oldInner w τ)) raw) := by
    refine ⟨⟨layout,?_,pos,built.pending chain width,shape.band_allowance built.models _⟩,space,
      built.resident (a.ready _).pin (a.ready _).chain width⟩
    have := space.size layout
    unfold peak
    omega
  have cover : ClippedChain (oldInner w τ) (RevFamily w τ) ⊆ upperVertices (oldInner w τ) := by
    obtain ⟨loc,_,mem,read⟩ := a.paths w.ext (fun _ _ lk => lk)
    intro z m
    rw [←mem_upperChain,←(a.ready (!b)).chain.order]
    exact List.mem_map.mpr ⟨loc z,mem _ m,read.eval _ m⟩
  have cursors := built.cursors cover gp rep.geometry.dis.symm cuts width pos
  have maint := Funded.maintains inc cap (a.ready _) (a.ready _) gp rep.geometry.dis.symm
    (fun _ sub => front_pinned w.post sub) a.paths a.signs a.routes
  exact maint.stable ⟨_,live,cursors,reverseFuel_credit built.models⟩ pos W

end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse
