module
public import DCH.Unified.Merger.TwoPhaseEngine.FrontPaths
public import DCH.Unified.Merger.TwoPhaseEngine.RayRoutes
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

theorem reverse_profile (change : PerturbedEdit I K b p xs J G flip) (legal : J.Legal) (chords : Chords x (!b)) (ends : ClearEnds data (!b)) :
    ∀ᶠ τ in levels, Wing.Profile data (!b) τ ((painted τ J G).side (!b)).toFinset
      (x.family τ (!b)) := by
  filter_upwards [reverse_paths post change legal chords ends,front_access post legal,
    Contact.guards post.pins (!b)] with τ paths lane guards
  obtain ⟨loc,path,mem,walk⟩ := paths
  refine Wing.profile_of_guards (lane _) path (guards.clear ends) ?_ ?_
  · intro z m
    rw [←mem_upperChain,←(lane (!b)).chain.order]
    exact List.mem_map.mpr ⟨_,mem _ m,(walk true).eval _ m⟩
  intro k mk
  have eq := post.model.retained (!b)
  rw [retainedCuts,ite_eq_right (by simp : (!b) ≠ b)] at eq
  have hit := List.mem_map_of_mem (f:=fun c : Cut => (c.addr,c.left,c.right)) mk
  rw [eq] at hit
  obtain ⟨u,mu,e⟩ := List.mem_map.mp hit
  simp only [Prod.mk.injEq] at e
  rw [post.model.other,←e.2.1,←e.2.2]
  exact chord_points chords mu

/-- Direct walks may also be used on the legacy uncompressed heap. -/
theorem explicit_on_frame (complete : SpineCore.Complete r h)
    {g : Heap} (sub : Seed.Contains ext g) (d : Bool) : PinnedLane.Explicit data g d := by
  obtain ⟨_,_,sl⟩ := post.slab
  obtain ⟨_,_,_,live,ov⟩ := sl.full complete
  intro v m
  obtain ⟨_,_,⟨_,rd,_,tag⟩,_⟩ := post.live d _ m
  have mark := tag.resolve_right (fun k => SpineCore.Extract.plain_tag live ov k.2.1 k.2.2.2)
  rintro ⟨_,lk,key⟩
  rw [Option.some.inj (lk.symm.trans (sub _ _ rd)),mark] at key
  cases eq : v.shortcut <;> simp [eq,DCH.Unified.JoinDelete.optPtr] at key

theorem reverse_routes (complete : SpineCore.Complete r h) (change : PerturbedEdit I K b p xs J G flip) (legal : J.Legal) (chords : Chords x (!b)) (ends : ClearEnds data (!b)) :
    ∀ᶠ τ in levels, Routes data b τ ext ((painted τ J G).side b).toFinset
      ((painted τ J G).side (!b)).toFinset (x.family τ (!b)) := by
  filter_upwards [reverse_profile post change legal chords ends,front_access post legal,
    Wing.frame_signs ext data (!b)] with τ p lane signs
  exact p.routes signs (lane _) (fun _ sub => front_pinned post sub _)
    (fun _ sub => explicit_on_frame post complete sub _)

end DCH.Unified.Merger.TwoPhaseEngine
