module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.CreateWindowFrame
public import DCH.Merger.CreateJumpSpec
public import DCH.Merger.ApplyShortcuts
import Mathlib.Tactic

/-! Any vertex omitted by the three samples has two witnesses in the same old extent. Expansion is used only in the proof. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay CreateShortcuts ShortcutRuns MarkerGap Cslib.Algorithms.Lean
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

namespace CreateShortcuts
open ShortcutGuardScan (Ordered Increasing)
variable {l mid r : List CutGuard} {ms : List Point} {blocks : List Block}

variable {K N : Finset Shortcut} {x : ℝ} {old next : List CutGuard} {g : CutGuard}

open ShortcutGuardScan (CutHits)
variable {o : Result × List CutGuard} {p q z : Point} {parts : List (List Point)}

private theorem omitted_ends {xs : List Point} (ord : Sorted xs)
    (mem : p∈xs) (miss : p∉compress xs) :
    ∃q∈xs,∃z∈xs,q.1<p.1 ∧ p.1<z.1 := by
  match xs with
  | [] | [_] | [_,_] => exact (miss mem).elim
  | u::v::w::ws =>
    have ne : w::ws≠[] := by simp
    let y := (w::ws).getLast ne
    have ymem : y∈w::ws := List.getLast_mem _
    have wmem : p∈w::ws := by
      rcases List.mem_cons.mp mem with e|m
      · exact (miss (by simp [compress,e])).elim
      rcases List.mem_cons.mp m with e|m
      · exact (miss (by simp [compress,e])).elim
      exact m
    refine ⟨u,List.mem_cons_self,y,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ymem),
      (List.pairwise_cons.mp ord).1 _ (List.mem_cons_of_mem _ wmem),?_⟩
    have ord' : (w::ws).Pairwise (fun x y => x.1<y.1 ∨ x=y) :=
      (List.pairwise_cons.mp (List.pairwise_cons.mp ord).2).2.imp (fun h => Or.inl h)
    exact (ord'.rel_getLast_of_rel_getLast_getLast wmem (Or.inr rfl)).resolve_right
      (fun e => miss (by simp [compress,e]))

theorem omitted_guard (fit : Fits old blocks parts) (ord : Sorted (data parts))
    (mem : p∈data parts) (miss : p∉columns blocks) :
    ∃g∈old,∃q∈data parts,∃z∈data parts,
      CutHits g q ∧ CutHits g z ∧ q.1<p.1 ∧ p.1<z.1 := by
  induction fit with
  | nil => simp [data] at mem
  | @vertex v tail rest _ ih =>
    change p∈v::data rest at mem
    change p∉v::columns tail at miss
    obtain ⟨g,mg,u,mu,w,mw,bounds⟩ := ih (List.pairwise_cons.mp ord).2
      ((List.mem_cons.mp mem).resolve_left (fun e => miss (List.mem_cons.mpr (.inl e))))
      (fun h => miss (List.mem_cons_of_mem _ h))
    exact ⟨g,mg,u,List.mem_cons_of_mem v mu,w,List.mem_cons_of_mem v mw,bounds⟩
  | @hidden guard xs tail rest mg inside _ ih =>
    change Sorted (xs++data rest) at ord
    change p∈xs++data rest at mem
    change p∉compress xs++columns tail at miss
    rcases List.mem_append.mp mem with h|h
    · obtain ⟨u,mu,w,mw,bounds⟩ := omitted_ends (List.pairwise_append.mp ord).1 h
        (fun m => miss (List.mem_append_left _ m))
      exact ⟨guard,mg,u,List.mem_append_left _ mu,w,List.mem_append_left _ mw,inside _ mu,inside _ mw,bounds⟩
    · obtain ⟨g,mg,u,mu,w,mw,bounds⟩ := ih (List.pairwise_append.mp ord).2.1 h
        (fun m => miss (List.mem_append_right _ m))
      exact ⟨g,mg,u,List.mem_append_right xs mu,w,List.mem_append_right xs mw,bounds⟩

/-- The expansion need only agree inside the open interval being written.
A run straddling a boundary may be sampled on both sides of it. -/
def Samples (T : Finset Point) (a b : ℝ) (old : List CutGuard) (blocks : List Block) : Prop :=
  ∃parts,Fits old blocks parts ∧ Sorted (data parts) ∧
    ∀p : Point,p.1∈Ioo a b → (p∈data parts ↔ p∈upperVertices T)

theorem Window.samples {get : CutGuard → Links} {xs : List Point}
    (w : Window a b l mid r) (index : Extents T H (l++mid++r))
    (table : JumpTable T (l++mid++r) get)
    (sorted : Sorted xs) (clipped : ∀p : Point,p.1∈Ioo a b → (p∈xs ↔ p∈ClippedChain T H)) :
    Samples T a b (l++mid++r) (pack get mid xs).ret := by
  have sub := Window.sub l mid r
  obtain ⟨parts,fit,incr,eq⟩ := pack_spec table sub.subset (index.order.sublist sub) sorted
  exact ⟨parts,fit,incr,fun p inside => (eq p).trans
    (expanded_iff w index (Ioo_subset_Icc_self inside) (clipped p inside))⟩

end CreateShortcuts

end DCH.Merger
