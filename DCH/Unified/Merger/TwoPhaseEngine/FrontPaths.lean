module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactPaths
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


def ClearEnds (x : Data) (d : Bool) :=
  ∀ k ∈ x.cuts d, ∀ l r, SpineFront.Bracket (x.lane d) k l r →
    l.shortcut = none ∧ r.shortcut = none

theorem front_path (legal : J.Legal) (d : Bool) (ends : ClearEnds data d) :
    ∀ᶠ τ in levels, ∃ loc,
      Contact.AccessPath data d ext τ ((painted τ J G).side d).toFinset (x.family τ d) loc := by
  filter_upwards [front_access post legal,post.model.exact,Contact.guards post.pins d]
    with τ lane now guards
  exact Contact.access_path (lane d) (now d).2.2 (guards.clear ends) (now d).1.region lo

theorem front_paths (legal : J.Legal) (ends : ∀ d, ClearEnds data d) :
    ∀ᶠ τ in levels, ∀ d, ∃ loc,
      Contact.AccessPath data d ext τ ((painted τ J G).side d).toFinset (x.family τ d) loc :=
  eventually_all.mpr (fun d => front_path post legal d (ends d))

theorem reverse_paths (change : PerturbedEdit I K b p xs J G flip) (legal : J.Legal)
    (chords : Chords x (!b)) (ends : ClearEnds data (!b)) :
    ∀ᶠ τ in levels,
      let T := ((painted τ J G).side (!b)).toFinset
      let H := x.family τ (!b)
      ∃ loc, Contact.AccessPath data (!b) ext τ T H loc ∧
        (∀ a ∈ ClippedChain T H, loc a ∈ data.lane (!b)) ∧
        ∀ east, Wing.Path east T H τ ext loc := by
  filter_upwards [front_path post legal (!b) ends,reverse_path_of_front post change chords,front_access post legal]
    with τ access rev lane
  intro T H
  obtain ⟨loc,path⟩ := access
  obtain ⟨out,_,mem,ok⟩ := rev ext (fun _ _ rd => rd)
  refine ⟨loc,path,path.complete (lane _).pin ?_⟩
  intro v m
  apply mem_upperChain.mp
  rw [←(lane (!b)).chain.order]
  exact List.mem_map.mpr ⟨out v,mem _ m,ok.eval _ m⟩

theorem front_contacts (legal : J.Legal) (ends : ClearEnds data b) :
    ∀ᶠ τ in levels,
      let S := ((painted τ J G).side (!b)).toFinset
      let T := ((painted τ J G).side b).toFinset
      let H := x.family τ b
      ∃ loc, Contact.AccessPath data b ext τ T H loc ∧
        (∀ k ∈ H, k.Local (upperClosure S) (upperClosure T)) ∧
        Contact.Input data (!b) ext τ S T H loc := by
  filter_upwards [front_path post legal b ends,front_access post legal,Stage2Input.ofPostFront post legal,
    Contact.signs (data.lane (!b)) (data.lane b)] with τ paths lane pre sg
  intro S T H
  obtain ⟨e,_⟩ := pre
  obtain ⟨loc,path⟩ := paths
  refine ⟨loc,path,fun k m => (e.fr.cuts k m).shrink Set.Subset.rfl e.fr.shrink,?_⟩
  obtain ⟨mem,steps⟩ := path.raw (lane _)
  refine ⟨lane _,?_,steps,?_,fun k m => (e.fr.cuts k m).shrink Set.Subset.rfl e.fr.shrink,?_,e.fr.gp,e.fr.dis⟩
  · rw [Bool.not_not];exact lane _
  · rw [Bool.not_not];exact mem
  rw [Bool.not_not];exact sg

end DCH.Unified.Merger.TwoPhaseEngine
