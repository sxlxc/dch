module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseTail
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseWipe
import Mathlib.Tactic

/-! After exposing both endpoints the physical interval is ready for fresh insertion. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.AdjacentRun
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}


variable {y : Data}

theorem exposed_lookup (g : Heap) (l r : Loc) (i : ℕ) :
    (exposed g l r).lookup i = (g.lookup i).map
      (fun row => if i = l.addr ∨ i = r.addr then Function.update row 7 .nil else row) := by
  rw [exposed]
  by_cases hit : i = l.addr
  · subst i
    by_cases same : l.addr = r.addr
    · simp only [←same]
      cases lk : g.lookup l.addr <;> simp [updField,lk,Function.update_idem]
    rw [updField_lookup_ne _ _ (fun h => same (Option.some.inj h).symm)]
    cases lk : g.lookup l.addr <;> simp [updField,lk]
  have off := updField_lookup_ne (h:=g) 7 .nil
    (show some l.addr ≠ some i from fun m => hit (Option.some.inj m).symm)
  by_cases right : i = r.addr
  · subst i
    let t := updField g (some l.addr) 7 .nil
    change (updField t (some r.addr) 7 .nil).lookup r.addr = _
    have same : t.lookup r.addr = g.lookup r.addr := off
    cases lk : g.lookup r.addr <;> simp [updField,same,lk]
  rw [updField_lookup_ne _ _ (fun h => right (Option.some.inj h).symm),off]
  simp [hit,right]

theorem pack_after (fr : Frame x h root d vs gone cs g) (lane : x.lane d = pre ++ vs ++ tail)
    (west : Separate vs pre) (east : Separate vs tail)
    (del : Removed root d h (x.cuts d) gone cs k) (eq : agrees root (x.cuts d) g k)
    (lanes : ∀ b, y.lane b = (x.lane b).map (wipe vs))
    (clean : ∀ i, f.lookup i = (k.lookup i).map
      (fun row => if i ∈ vs.map Loc.addr then Function.update row 7 .nil else row))
    (span : ∀ i, i ∈ vs.map Loc.addr ↔ i ∈ mid.map Loc.addr ∨ i = l.addr ∨ i = r.addr)
    (outside : ∀ i ∈ mid.map Loc.addr, i ≠ l.addr ∧ i ≠ r.addr) :
    Packed (Shaded y mid) f (exposed g l r) := by
  have sub : vs ⊆ x.lane d := by intro v mem;simp [lane,mem]
  have pack := fr.packed sub del eq
  refine ⟨fun i => ?_⟩
  rw [exposed_lookup,pack.lookup,clean]
  have change := wipe_shaded fr.state lane west east lanes i
  cases lk : k.lookup i with
  | none => rfl
  | some row =>
    simp only [Option.map_some,Option.some.injEq,compress,change]
    by_cases mem : i ∈ vs.map Loc.addr
    · have yes : Shaded y vs i := .inr mem
      rw [ite_eq_left yes,ite_eq_left mem]
      rcases (span i).mp mem with inside | tip
      · rw [ite_eq_right (not_or.mpr (outside i inside)),
          ite_eq_left (show Shaded y mid i from .inr inside)]
        simp
      have no : ¬Shaded y mid i := not_or.mpr ⟨wiped_clear lanes i mem,
        fun n => not_or.mpr (outside _ n) tip⟩
      rw [ite_eq_left tip,ite_eq_right no]
      simp
    have off := not_or.mp (mt (span i).mpr mem)
    rw [ite_eq_right mem,ite_eq_right off.2]
    simp [Shaded,mem,off.1]

theorem fresh_frame (a : State y root f) (links : Links f root d (y.cuts d))
    (inc : mid ⊆ y.lane d) (blank : ∀ v ∈ mid, v.shortcut = none)
    (pack : Packed (Shaded y mid) f g) : Frame y f root d mid [] (y.cuts d) g := by
  have fixed (i) (m : i ∈ root :: (y.cuts d).flatMap Cut.ids) : g.lookup i = f.lookup i :=
    pack.keep (fun hit => shaded_off a inc hit m)
  have stable : Stable f f root d (y.cuts d) := ⟨links,fun _ _ _ _ => id⟩
  refine ⟨a,stable.transfer fixed,List.Perm.refl _,by simp,fun i _ => pack.lookup i,
    ⟨f,.init,fixed⟩,?_⟩
  intro v mv i hit
  cases (blank v mv).symm.trans hit

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.AdjacentRun
