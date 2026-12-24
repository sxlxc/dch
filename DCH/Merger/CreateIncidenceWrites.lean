module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.CreateFromBuffer
import Mathlib.Tactic

/-! Sparse writes of the two cutting incidences of each changed extent. The function represents the per-vertex field in the clipped list. An update is one addressed field write. -/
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

abbrev Fields := Point → Option CutGuard

def both (edge : Fields) (g : CutGuard) (val : Option CutGuard) : Fields :=
  Function.update (Function.update edge (facePoint g.cut g.lo) val) (facePoint g.cut g.hi) val

theorem both_hit (t : EndsAt g p) (edge : Fields) (v : Option CutGuard) :
    both edge g v p=v := by
  rcases t with rfl|rfl <;> simp [both,Function.update_apply]

theorem both_miss (t : ¬EndsAt g p) (edge : Fields) (v : Option CutGuard) :
    both edge g v p=edge p := by
  have no := not_or.mp t
  simp [both,no.1,no.2]

def paint (val : CutGuard → Option CutGuard) (edge : Fields) : List CutGuard → TimeM ℕ Fields
  | [] => do
    TimeM.tick 1
    pure edge
  | g::gs => do
    TimeM.tick 13
    let tab ← paint val edge gs
    pure (both tab g (val g))

variable {rows stale fresh next : List CutGuard} {val : CutGuard → Option CutGuard}

theorem paint_cost (val : CutGuard → Option CutGuard) (edge : Fields) (rows : List CutGuard) :
    (paint val edge rows).time=13*rows.length+1 := by
  induction rows <;> simp_all [paint]
  omega

theorem paint_hit (ord : Ordered old) (sub : rows⊆old) (m : g∈rows) (t : EndsAt g p) :
    (paint val edge rows).ret p=val g := by
  induction rows with
  | nil => cases m
  | cons h hs ih =>
    simp only [paint,TimeM.ret_bind,TimeM.ret_pure]
    by_cases same : EndsAt h p
    · rw [both_hit same,same.unique ord (sub List.mem_cons_self) (sub m) t]
    rw [both_miss same]
    exact ih (fun _ n => sub (List.mem_cons_of_mem _ n))
      ((List.mem_cons.mp m).resolve_left (fun eq => same (eq ▸ t)))

theorem paint_miss (away : ∀g∈rows,¬EndsAt g p) : (paint val edge rows).ret p=edge p := by
  induction rows with
  | nil => simp [paint]
  | cons g gs ih =>
    obtain ⟨outside,rest⟩ := List.forall_mem_cons.mp away
    simp only [paint,TimeM.ret_bind,TimeM.ret_pure,both_miss outside,ih rest]

def patchLinks (edge : Fields) (stale fresh : List CutGuard) : TimeM ℕ Fields := do
  let cleared ← paint (fun _ => none) edge stale
  paint some cleared fresh

structure Change (old stale fresh next : List CutGuard) : Prop where
  was : stale⊆old
  exact_ : ∀g,g∈next ↔ g∈fresh ∨ (g∈old ∧ g∉stale)

theorem Change.update (chg : Change old stale fresh next) (prior : Ordered old) (ord : Ordered next)
    (inc : Incidences old edge) :
    let out := patchLinks edge stale fresh
    Incidences next out.ret ∧ out.time=13*stale.length+13*fresh.length+2 := by
  have issued : fresh⊆next := fun _ m => (chg.exact_ _).mpr (.inl m)
  simp only [patchLinks,TimeM.ret_bind,TimeM.time_bind,paint_cost]
  refine ⟨?_,by omega⟩
  intro p g
  by_cases edit : ∃h∈fresh,EndsAt h p
  · obtain ⟨h,m,t⟩ := edit
    rw [paint_hit ord issued m t]
    constructor
    · intro eq
      cases eq
      exact ⟨issued m,t⟩
    · rintro ⟨gm,gt⟩
      rw [t.unique ord (issued m) gm gt]
  have no : ∀h∈fresh,¬EndsAt h p := fun h m t => edit ⟨h,m,t⟩
  rw [paint_miss no]
  by_cases removed : ∃h∈stale,EndsAt h p
  · obtain ⟨h,m,t⟩ := removed
    rw [paint_hit prior chg.was m t]
    constructor
    · intro h;cases h
    · rintro ⟨gm,gt⟩
      rcases (chg.exact_ _).mp gm with f|⟨prev,n⟩
      · exact (edit ⟨g,f,gt⟩).elim
      · exact (n ((t.unique prior (chg.was m) prev gt) ▸ m)).elim
  have kept : ∀h∈stale,¬EndsAt h p := fun h m t => removed ⟨h,m,t⟩
  rw [paint_miss kept,inc,chg.exact_]
  grind

end CreateShortcuts

end DCH.Merger
