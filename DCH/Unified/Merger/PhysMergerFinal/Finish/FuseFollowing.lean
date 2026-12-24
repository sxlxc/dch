module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseJobs
public import DCH.Unified.Merger.SpineCore.Representation
import Mathlib.Tactic

/-! The two descriptors of a selected vertex reside in neighboring sites of equal polarity. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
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


open SpineCore
variable {zs us ws ss : List SiteData} {m e : SiteData}

private theorem next_polarity (p : ∀ q ∈ zs, q.polarity = b)
    (r : ∀ q ∈ us, q.polarity = !b)
    (eq : interleave n zs us = ws ++ m::e::ss)
    (k : m.hi.kind = .established) :
    e.polarity = m.polarity := by
  induction n generalizing zs us ws b with
  | zero => simp [interleave] at eq
  | succ n ih =>
    cases zs with
    | nil => simp [interleave] at eq
    | cons z zs =>
      have pol := p z List.mem_cons_self
      have tail := fun q (h : q ∈ zs) => p q (.tail _ h)
      rw [interleave] at eq
      cases ws with
      | nil =>
        obtain ⟨rfl,rest⟩ := List.cons.inj eq
        simp only [k,reduceCtorEq,↓reduceIte] at rest
        cases n <;> cases zs <;> simp only [interleave,List.cons.injEq,reduceCtorEq] at rest
        obtain ⟨rfl,_⟩ := rest
        exact (tail _ List.mem_cons_self).trans pol.symm
      | cons w ws =>
        have rest := (List.cons.inj eq).2
        split at rest
        · exact ih (b:=!b) r (by simpa using tail) rest
        exact ih tail r rest

theorem consecutive (ov : SpineOverlay x h g) (eq : spine x = ws ++ m::e::ss)
    (kind : m.hi.kind = .established) : e.polarity = m.polarity := by
  have pol (d : Bool) (z : SiteData) (hz : z ∈ History.plain x d) : z.polarity = d := by
    rw [←ov.streams] at hz
    exact beq_iff_eq.mp (List.mem_filter.mp hz).2
  exact next_polarity (pol false) (pol true) eq kind

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
