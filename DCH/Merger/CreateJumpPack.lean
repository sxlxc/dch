module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.CreateJumpRead
import Mathlib.Tactic

/-! Scan the old clipped vertices in tandem with the extent list. A cut consumes its own cutting points and supplies a bounded block from the original source chain. -/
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

def before (g : CutGuard) (xs : List Point) :=
  readWhile (fun p : Point => decide (p.1<g.lo)) xs

def through (g : CutGuard) (xs : List Point) :=
  readWhile (fun p : Point => decide (p.1≤g.hi)) (before g xs).rest

def pack (get : CutGuard → Links) : List CutGuard → List Point → TimeM ℕ (List Block)
  | [],xs => do
    TimeM.tick (8*xs.length+1)
    pure (xs.map single)
  | g::gs,xs => do
    let lo := before g xs
    let hi := through g xs
    TimeM.tick (6*lo.visits+6*hi.visits+10*lo.taken.length+4)
    let step ← jump get g
    let tail ← pack get gs hi.rest
    pure (lo.taken.map single++step::tail)

theorem pack_cost (get : CutGuard → Links) (mid : List CutGuard) (xs : List Point) :
    (pack get mid xs).time≤16*xs.length+37*mid.length+1 ∧
    (pack get mid xs).ret.length≤xs.length+mid.length := by
  induction mid generalizing xs with
  | nil => simp [pack];omega
  | cons g gs ih =>
    have ⟨a,b⟩ := readWhile_cost (fun p : Point => decide (p.1<g.lo)) xs
    have ⟨c,d⟩ := readWhile_cost (fun p : Point => decide (p.1≤g.hi)) (before g xs).rest
    change (before g xs).taken.length+(before g xs).rest.length=xs.length at a
    change (before g xs).visits=(before g xs).taken.length+1 at b
    change (through g xs).taken.length+(through g xs).rest.length=(before g xs).rest.length at c
    change (through g xs).visits=(through g xs).taken.length+1 at d
    obtain ⟨work,size⟩ := ih (through g xs).rest
    simp only [pack,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure,TimeM.ret_pure,
      TimeM.ret_bind,jump,List.length_cons,List.length_append,List.length_map]
    omega

abbrev Sorted (xs : List Point) := xs.Pairwise (fun p q => p.1<q.1)

theorem take_spec (sorted : Sorted xs) (g : CutGuard) :
    (before g xs).taken=xs.filter (fun p => decide (p.1<g.lo)) ∧
    (through g xs).rest=xs.filter (fun p => decide (g.hi<p.1)) := by
  obtain ⟨front,rest⟩ := readWhile_spec (fun p : Point => decide (p.1<g.lo)) xs sorted
    (fun _ _ lt h => decide_eq_true (lt.trans (of_decide_eq_true h)))
  change (before g xs).rest=_ at rest
  have ord : Sorted (before g xs).rest := rest ▸ sorted.filter _
  have high := (readWhile_spec (fun p : Point => decide (p.1≤g.hi)) _ ord
    (fun _ _ lt h => decide_eq_true (lt.le.trans (of_decide_eq_true h)))).2
  refine ⟨front,?_⟩
  unfold through
  rw [high,rest,List.filter_filter]
  apply List.filter_congr
  intro p _
  apply Bool.eq_iff_iff.mpr
  simp
  have := g.width
  grind

def Expanded (T : Finset Point) (mid : List CutGuard) (xs : List Point) (p : Point) :=
  (p∈xs ∧ ∀g∈mid,¬CutHits g p) ∨ (p∈upperVertices T ∧ ∃g∈mid,CutHits g p)

theorem expanded_cons (T : Finset Point) (sorted : Sorted xs) (ord : ∀h∈mid,g.hi<h.lo) (p : Point) :
    Expanded T (g::mid) xs p ↔ p∈(before g xs).taken ∨ p∈run T g ∨
      Expanded T mid (through g xs).rest p := by
  have pre (h) (m : h∈mid) (hit : CutHits h p) : g.hi<p.1 := (ord h m).trans_le hit.1
  rw [(take_spec sorted g).1,(take_spec sorted g).2,in_run]
  simp only [Expanded,List.mem_filter,decide_eq_true_eq,List.forall_mem_cons,List.exists_mem_cons_iff]
  have := g.width
  unfold CutHits at *
  simp only [mem_Icc] at *
  grind

theorem expanded_after (sorted : Sorted xs) (ord : ∀h∈mid,g.hi<h.lo) {p : Point}
    (h : Expanded T mid (through g xs).rest p) : g.hi<p.1 := by
  rcases h with ⟨m,_⟩|⟨_,k,m,hit⟩
  · rw [(take_spec sorted g).2] at m
    exact of_decide_eq_true (List.mem_filter.mp m).2
  · exact (ord k m).trans_le hit.1

end ShortcutRuns

end DCH.Merger
