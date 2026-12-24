module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.CreateJumpPack
import Mathlib.Tactic

/-! Expansion is a proof about the supplied source and cutting incidences. The program constructs only the compressed output. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay CreateShortcuts ShortcutRuns MarkerGap Cslib.Algorithms.Lean
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

namespace ShortcutRuns
open ShortcutGuardScan (Ordered Increasing CutHits)
variable {l mid r old : List CutGuard} {g : CutGuard} {xs : List Point} {blocks : List Block}

variable {get : CutGuard → Links} {parts : List (List Point)}

theorem expanded_sorted (sorted : Sorted xs) (ord : ∀h∈mid,g.hi<h.lo)
    (tail : Sorted (data parts)) (members : ∀p,p∈data parts ↔ Expanded T mid (through g xs).rest p) :
    Sorted ((before g xs).taken++(run T g++data parts)) := by
  have late (p) (m : p∈data parts) := expanded_after sorted ord ((members p).mp m)
  rw [(take_spec sorted g).1]
  apply List.pairwise_append.mpr
  refine ⟨sorted.filter _,List.pairwise_append.mpr ⟨sorted_run _ _,tail,?_⟩,?_⟩
  · exact fun p pm q qm => (in_run.mp pm).2.2.trans_lt (late _ qm)
  · intro p pm q qm
    have lo := of_decide_eq_true (List.mem_filter.mp pm).2
    rcases List.mem_append.mp qm with m|m
    · exact lo.trans_le (in_run.mp m).2.1
    · exact (lo.trans_le g.width).trans (late _ m)

theorem pack_spec (table : JumpTable T old get) (sub : mid⊆old) (ord : Ordered mid)
    (sorted : Sorted xs) :
    ∃parts,Fits old (pack get mid xs).ret parts ∧ Sorted (data parts) ∧
      ∀p,p∈data parts ↔ Expanded T mid xs p := by
  induction mid generalizing xs with
  | nil =>
    refine ⟨xs.map (fun p => [p])++[],?_,?_,?_⟩
    · simpa [pack] using (Fits.nil (G:=old)).prepend xs
    · rw [self_data];simpa [data] using sorted
    · rw [self_data];simp [data,Expanded]
  | cons g gs ih =>
    have mem := sub List.mem_cons_self
    obtain ⟨low,next⟩ := List.pairwise_cons.mp ord
    have sort : Sorted (through g xs).rest := by
      rw [(take_spec sorted g).2]
      exact sorted.filter _
    obtain ⟨rest,fit,incr,members⟩ := ih (fun _ m => sub (List.mem_cons_of_mem _ m)) next sort
    let pre := (before g xs).taken
    refine ⟨pre.map (fun p => [p])++(run T g::rest),?_,?_,?_⟩
    · simp only [pack,TimeM.ret_bind,TimeM.ret_pure,(jump_correct table mem).1]
      exact (Fits.hidden mem (fun _ m => (in_run.mp m).2) fit).prepend pre
    · rw [self_data]
      exact expanded_sorted sorted low incr members
    · intro p
      rw [self_data,expanded_cons T sorted low]
      change p∈pre++(run T g++data rest) ↔ _
      rw [List.mem_append,List.mem_append,members]

theorem expanded_iff (w : CreateShortcuts.Window a b l mid r) (index : Extents T H (l++mid++r)) {p : Point}
    (inside : p.1∈Icc a b) (clipped : p∈xs ↔ p∈ClippedChain T H) :
    Expanded T mid xs p ↔ p∈upperVertices T := by
  by_cases hit : ∃g∈mid,CutHits g p
  · have no : ¬∀g∈mid,¬CutHits g p := by
      obtain ⟨g,m,h⟩ := hit
      exact fun f => f _ m h
    simp [Expanded,hit,no]
  have clear (k) (kh : k∈H) : p.1∉k.extent (upperClosure T) := by
    obtain ⟨g,gm,rfl⟩ := (index.members k).mp kh
    rw [index.geometry _ gm]
    simp only [List.mem_append] at gm
    rcases gm with (m|m)|m
    · exact w.outside (List.mem_append_left _ m) inside
    · exact fun h => hit ⟨g,m,h⟩
    · exact w.outside (List.mem_append_right _ m) inside
  have strict (inT : p∈upperClosure T) (k) (kh : k∈H) : p.2<k.height p.1 := by
    by_contra! high
    obtain ⟨y,hy,mem⟩ := inT
    exact clear k kh ⟨y,high.trans hy,mem⟩
  constructor
  · rintro (⟨m,_⟩|⟨m,_⟩)
    · have hp := clipped.mp m
      exact extreme_of_strict_cuts (convex_upperClosure T) hp (strict hp.1.1)
    · exact m
  · intro v
    have active : p∈clippedRegion (upperClosure T) H := mem_clippedRegion.mpr ⟨v.1,fun k m => (strict v.1 _ m).le⟩
    refine .inl ⟨clipped.mpr ⟨active,?_⟩,fun g m h => hit ⟨g,m,h⟩⟩
    exact fun _ ma _ mb => v.2 ma.1 mb.1

theorem packed_blocks (w : CreateShortcuts.Window a b l mid r) (index : Extents T H (l++mid++r))
    (plan : MarkerSchedule Z a b E gs) (table : JumpTable T (l++mid++r) get)
    (sorted : Sorted xs) (clipped : ∀p : Point,p.1∈Ioo a b → (p∈xs ↔ p∈ClippedChain T H)) :
    Blocks T (l++mid++r) gs (pack get mid xs).ret := by
  have sub := Window.sub l mid r
  obtain ⟨parts,fit,incr,eq⟩ := pack_spec table sub.subset (index.order.sublist sub) sorted
  refine ⟨parts,fit,incr,?_⟩
  intro m mm p px
  have inside := gap_between plan mm px
  exact (eq p).trans (expanded_iff w index (Ioo_subset_Icc_self inside) (clipped p inside))

end ShortcutRuns

end DCH.Merger
