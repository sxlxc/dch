module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.CreateForwardPatch
import Mathlib.Tactic

/-! A clipped vertex carries an optional incidence to its cutting record. A local walk reads the predecessor once, then accepts only left cutting incidences on the remaining vertices. -/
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

open ApplyShortcuts (facePoint extent_end Predecessor)
variable {old : List CutGuard} {g h : CutGuard} {p q : Point}
  {edge : Point → Option CutGuard} {buf : Reestablish.Buffer} {x : ℝ}

def EndsAt (g : CutGuard) (p : Point) :=
  p=facePoint g.cut g.lo ∨ p=facePoint g.cut g.hi

theorem EndsAt.range (t : EndsAt g p) : p.1∈Icc g.lo g.hi := by
  rcases t with rfl|rfl
  · exact ⟨le_rfl,g.width⟩
  · exact ⟨g.width,le_rfl⟩

def Incidences (old : List CutGuard) (edge : Point → Option CutGuard) :=
  ∀p g,edge p=some g ↔ g∈old ∧ EndsAt g p

theorem EndsAt.unique (ord : Ordered old) (mg : g∈old) (mh : h∈old)
    (tg : EndsAt g p) (th : EndsAt h p) : g=h := by
  rcases ordered_alternatives ord mg mh with eq|low|high
  · exact eq
  · exact (low.not_ge (th.range.1.trans tg.range.2)).elim
  · exact (high.not_ge (tg.range.1.trans th.range.2)).elim

def probe (edge : Point → Option CutGuard) (a : ℝ) (p : Point) : Option CutGuard :=
  Option.bind (edge p) fun g =>
  if a≤g.hi ∧ (p.1≤a ∨ p.1=g.lo) then some g else none

theorem probe_iff (inc : Incidences old edge) :
    probe edge a p=some g ↔ g∈old ∧ EndsAt g p ∧ a≤g.hi ∧ (p.1≤a ∨ p.1=g.lo) := by
  unfold probe
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨k,m,eq⟩
    split at eq
    · rename_i ok
      cases eq
      exact ⟨((inc _ _).mp m).1,((inc _ _).mp m).2,ok⟩
    · contradiction
  · rintro ⟨m,t,f⟩
    exact ⟨g,(inc _ _).mpr ⟨m,t⟩,ite_eq_left f⟩

def trace (edge : Point → Option CutGuard) (a : ℝ) : List Point → TimeM ℕ (List CutGuard)
  | [] => do
    TimeM.tick 1
    pure []
  | p::ps => do
    TimeM.tick 14
    let rest ← trace edge a ps
    pure ((probe edge a p).toList++rest)

theorem trace_cost (edge : Point → Option CutGuard) (a : ℝ) (ps : List Point) :
    (trace edge a ps).ret=ps.filterMap (probe edge a) ∧ (trace edge a ps).time=14*ps.length+1 := by
  induction ps with
  | nil => simp [trace]
  | cons p ps ih =>
    cases eq : probe edge a p <;> simp [trace,ih,eq] <;> omega

theorem trace_order (inc : Incidences old edge) (ord : Ordered old) {ps : List Point}
    (sorted : ps.Pairwise (fun p q => max p.1 a<max q.1 a)) :
    Ordered (ps.filterMap (probe edge a)) := by
  apply List.pairwise_filterMap.mpr (sorted.imp ?_)
  intro p q lt g mg h mh
  obtain ⟨mg,tg,_,left⟩ := (probe_iff inc).mp mg
  obtain ⟨mh,th,_,right⟩ := (probe_iff inc).mp mh
  have eq : q.1=h.lo := right.resolve_left (fun low => lt.not_ge ((max_le low le_rfl).trans (le_max_right ..)))
  have less : g.lo<h.lo := by
    rw [←eq]
    exact (tg.range.1.trans (le_max_left ..)).trans_lt
      ((lt_max_iff.mp lt).resolve_right (le_max_right ..).not_gt)
  rcases ordered_alternatives ord mg mh with same|good|bad
  · exact (less.ne (congrArg CutGuard.lo same)).elim
  · exact good
  · exact (bad.not_ge (less.le.trans h.width)).elim

end CreateShortcuts

end DCH.Merger
