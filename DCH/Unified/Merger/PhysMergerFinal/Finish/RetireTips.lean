module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Conditions
public import DCH.Unified.Merger.TwoPhaseEngine.FrontRoutes
import Mathlib.Tactic

/-! The unchanged lane keeps its chords through renewal. On the edited
lane the only possible missing definition, starting from chords, is
the old tagged pivot. This also handles a demotion at the same coordinates. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Start
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out} {z : SiteData}
  {east : Bool} {value : Word}


variable {y : Data} {u' : Name} {q : TaggedPoint}

def Retired (w : Work root I J K G u b flip p xs h f s out) (y : Data) : Prop :=
  ∀ c ∈ y.cuts b, c.left.point ≠ w.a.pivot.point ∧ c.right.point ≠ w.a.pivot.point

theorem no_pivot (w : Work root I J K G u b flip p xs h f s out)
    (edit : PerturbedEdit I K b p xs J G flip) :
    w.a.pivot.point ∉ source J G b := by
  intro stuck
  have pts := w.post.model.src b
  rw [←pts] at stuck
  obtain ⟨v,mv,hv⟩ := List.mem_map.mp stuck
  obtain ⟨_,_,old,_⟩ := w.post.model.span
  obtain ⟨τ,⟨ctx,_⟩,key,chain⟩ := (w.ordered.and
    ((w.pivot_key edit).and w.post.model.exact)).exists
  have same := (key w.a.pivot (by simp [old])).mp rfl
  apply CutList.removed_absent ctx.fr.edit
  have live := List.mem_map_of_mem (f:=Loc.eval τ) mv
  rw [(chain b).2.1] at live
  rw [ctx.old,←same,Loc.eval,←hv]
  exact List.mem_toFinset.mpr live

theorem lane_retains (w : Work root I J K G u b flip p xs h f s out)
    {d : Bool} (old : q ∈ (w.x.lane d).map Loc.point)
    (keep : d = b → q ≠ w.a.pivot.point) : q ∈ source J G d := by
  rw [←w.post.model.src]
  by_cases eq : d = b
  · subst d
    obtain ⟨_,_,prev,now⟩ := w.post.model.span
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp old
    have diff : v ≠ w.a.pivot := fun eq => keep rfl (by rw [eq])
    apply List.mem_map_of_mem
    simp [prev,diff] at mv
    simp [now]
    tauto
  have e : d = !b := by cases b <;> cases d <;> first | rfl | contradiction
  subst d
  rwa [w.post.model.other]

theorem chord_after (w : Work root I J K G u b flip p xs h f s out)
    (origin : From w.data y J G) (result : Logical y J G u')
    {d : Bool} (old : Chords w.x d) (gone : d = b → Retired w y) :
    Chords y d := by
  intro c mc
  rw [result.sources]
  rcases origin _ _ mc with fresh|⟨v,mv,west,east⟩
  · exact fresh
  obtain ⟨a,ma,_,left,right⟩ := w.post.model.cuts _ _ mv
  obtain ⟨l,r⟩ := old a (CutList.retained_mem.mp ma).1
  refine ⟨lane_retains w (by rw [west,left];exact l) ?_,
    lane_retains w (by rw [east,right];exact r) ?_⟩
  · rintro rfl
    exact (gone rfl c mc).1
  rintro rfl
  exact (gone rfl c mc).2

theorem chord_after_iff (edit : PerturbedEdit I K b p xs J G flip)
    (origin : From w.data y J G) (result : Logical y J G u') (old : Chords w.x b) :
    Chords y b ↔ Retired w y := by
  refine ⟨?_,fun gone => chord_after w origin result old (fun _ => gone)⟩
  intro chord c mc
  have inside := chord c mc
  rw [result.sources] at inside
  exact ⟨fun eq => no_pivot w edit (eq ▸ inside.1),fun eq => no_pivot w edit (eq ▸ inside.2)⟩

theorem renewal_iff (edit : PerturbedEdit I K b p xs J G flip)
    (origin : From w.data y J G) (result : Logical y J G u') (old : ∀ d, Chords w.x d) :
    chorded.holds y J G ↔ Guarded y J G ∧ Retired w y := by
  constructor
  · rintro ⟨guards,live⟩
    exact ⟨guards,(chord_after_iff edit origin result (old b)).mp (live b)⟩
  rintro ⟨guards,gone⟩
  exact ⟨guards,fun d => chord_after w origin result (old d) (fun _ => gone)⟩

/-- The legacy reverse profile already entails a live pair for every cut. -/
theorem reverse_profile_iff (w : Work root I J K G u b flip p xs h f s out)
    (edit : PerturbedEdit I K b p xs J G flip) (legal : J.Legal) :
    (∀ᶠ τ in levels, Wing.Profile w.data (!b) τ ((painted τ J G).side (!b)).toFinset
      (w.x.family τ (!b))) ↔ Chords w.x (!b) := by
  refine ⟨?_,fun chords => reverse_profile w.post edit legal chords (clear_of_chords (w:=w) chords)⟩
  intro haveProfile c mc
  obtain ⟨_,profile⟩ := haveProfile.exists
  obtain ⟨v,mv,_,l,r⟩ := reverse_retained w.post c mc
  obtain ⟨_,west,east,_⟩ := profile.cuts v mv
  rw [l,w.post.model.other] at west
  rw [r,w.post.model.other] at east
  exact ⟨west,east⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish
