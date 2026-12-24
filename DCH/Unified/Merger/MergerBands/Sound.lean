module

public import DCH.Unified.Merger.MergerBands.Window
public import DCH.Unified.Merger.MergerBands.Geometry
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerBands.Renew
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Seeding
open CertRefine PerturbCmp Filter SymbolicCreate
open scoped Classical

structure Window.InPool (w : Window) (pool : Finset Point) : Prop where
  guards : ∀ g ∈ w.guards, ∀ x ∈ g.points, x ∈ activePool pool
  markers : ∀ x ∈ w.markers, x ∈ activePool pool
  vertices : ∀ x ∈ w.vertices, x ∈ activePool pool
  gaps : ∀ g ∈ w.gaps, ∀ x ∈ g.points, x ∈ activePool pool

def Window.Sound (w : Window) (t : Params) : Prop :=
  ∀ {S T : Finset Point} {H : Finset Shortcut}
    (G_eval : List Overlay.CutGuard) (gaps_eval : List (MarkerGap S T H)),
  (∀ g ∈ w.guards, g.denominatorsNeZero t) →
  (∀ g ∈ w.gaps, g.denominatorsNeZero t) →
  List.Forall₂ (fun g cg => g.Matches t cg) w.guards G_eval →
  w.gaps.map (·.eval t) = gaps_eval.map (fun m => (m.lo.1, m.hi.1)) →
  CreateShortcuts.Extents T H G_eval →
  ShortcutGuardScan.Increasing (w.markers.map (·.eval t)) →
  (w.vertices.map (·.eval t)).Pairwise (fun p q => p.1 < q.1) →
  gaps_eval.Pairwise (fun l r => l.hi.1 ≤ r.lo.1) →
  (∀ m ∈ gaps_eval, m.lo.1 ≤ m.hi.1) →
  (∀ m ∈ gaps_eval,
    MarkerGap.cutRun ((w.vertices.map (·.eval t)).filter
      (CreateShortcuts.eligibleAt m (MarkerGap.guarded T H (w.markers.map (·.eval t)).toFinset))) =
    m.guardedCut (MarkerGap.guarded T H (w.markers.map (·.eval t)).toFinset)) →
  (∀ s ∈ H, s.effective T ∧ s.Local (upperClosure S) (upperClosure T)) →
  (H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T)) →
  (∀ m ∈ gaps_eval, ∀ q ∈ w.markers.map (·.eval t), q.1 ∉ m.slab) →
  let sym := symCreate w.guards w.markers w.vertices w.gaps
  let o := CreateShortcuts.create G_eval (w.markers.map (·.eval t))
    (w.vertices.map (·.eval t)) (gaps_eval.map fun m => (m.lo.1, m.hi.1))
  let E := (w.markers.map (·.eval t)).toFinset
  List.Forall₂ (fun g cg => g.Matches t cg) sym.1 o.saved ∧
  List.Forall₂ (fun (s : SymShortcut) (sc : Shortcut) =>
    sc.left = s.left.eval t ∧ sc.right = s.right.eval t) sym.2 o.newCuts ∧
  symCreateFamily t sym = o.family ∧
  o.family = MarkerGap.renewed gaps_eval.toFinset E ∧
  (∀ k ∈ o.family, k.effective T ∧ k.Local (upperClosure S) (upperClosure T)) ∧
  (o.family : Set Shortcut).PairwiseDisjoint (fun h => h.extent (upperClosure T)) ∧
  (∀ p ∈ E, p ∈ frontier (clippedRegion (upperClosure T) H) →
    p ∈ frontier (clippedRegion (upperClosure T) o.family)) ∧
  (MarkerGap.Covers gaps_eval.toFinset E → CreateShortcuts.Four T o.family E) ∧
  CreateShortcuts.Sources o G_eval gaps_eval E

theorem Window.sound {w : Window} {pool : Finset Point} (p : w.InPool pool) :
    ∀ᶠ t in levels, w.Sound t :=
  symCreate_sound pool _ _ _ _ p.guards p.markers p.vertices p.gaps

def initial (V : List TaggedPoint) (D : List SymGap) : Window := ⟨[],[],V,D⟩

/-- The empty guard scan leaves every source vertex available. The emitted
chords match the exact directional sweep, in list order, at every common
realization of the two tapes. -/
theorem initial_sound {V : List TaggedPoint} {D : List SymGap} {pool : Finset Point}
    (p : (initial V D).InPool pool) :
    ∀ᶠ t in levels, ∀ {A B : List Point} (legal : (Inputs.mk A B).Legal)
      (b : Directional A B legal.1),
      GeneralPosition (A.toFinset ∪ B.toFinset : Finset Point) →
      Disjoint A.toFinset B.toFinset → b.Runs → b.Correct →
      (∀ g ∈ D, g.denominatorsNeZero t) →
      D.map (·.eval t) = columns b.out → V.map (·.eval t) = B →
      List.Forall₂ (fun (c : SymShortcut) (k : Shortcut) =>
        k.left = c.left.eval t ∧ k.right = c.right.eval t)
        (initial V D).result.2 b.out.cuts ∧
      symCreateFamily t (initial V D).result = b.out.cuts.toFinset ∧
      ∃ gs : List (MarkerGap A.toFinset B.toFinset ∅),
        gs.map (fun m => (m.lo.1,m.hi.1)) = columns b.out ∧
        gs.length ≤ 4 * (1+A.length+B.length) ∧
        InitialFamily A.toFinset B.toFinset gs b.out.cuts := by
  filter_upwards [symGapScan_agrees pool D V p.gaps p.vertices] with t agree
  intro A B legal b gp dis run correct den gaps points
  have hit := agree den
  rw [gaps,points,columns,Seed.initial_scan run] at hit
  refine ⟨hit,?_,initialFamily legal gp dis run correct⟩
  change symCreateFamily t ([],symGapScan D V) = _
  simp [symCreateFamily,forall₂_filterMap_evalOption hit]

end DCH.Unified.Merger.MergerBands.Renew
