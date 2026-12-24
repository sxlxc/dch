module

public import DCH.Merger.InitialQueue
import Mathlib.Tactic

/-! Costed merge of the two already ordered streak tapes. Each cell
of the output points to an existing run of splitter handles. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical GuardIndex
open scoped Classical

namespace Seeding
open Exchange MarkerGap
variable {S T : Finset Point} {G K : Finset Shortcut}
  {table : CandidateTable S} {other : CandidateTable T}
local notation "P" => SiteEnd S T G
local notation "Q" => SiteEnd T S K
local notation "X" => EdgeEquality S T G
local notation "Y" => EdgeEquality T S K
local notation "A" => discretize T G
local notation "B" => discretize S K

variable {e f : EdgeEquality S T G} {x y : EdgeEquality T S K}
  {l h z : ℝ}

variable {ps : List (HeldSegment T G table)} {qs : List (HeldSegment S K other)}
  {i : EdgeEquality S T G} {j : EdgeEquality T S K}

local notation "Fwd" => HeldSegment T G table
local notation "Rev" => HeldSegment S K other

def precedes (u : ℝ) : List (HeldSegment T G table) → Prop
  | [] => True
  | v::_ => u<v.a.point.1

theorem Pending.head (p : Pending ps l h) (lt : z<l) : precedes z ps := by
  cases ps with
  | nil => trivial
  | cons v tail => exact lt.trans_le ((p.exact_ v.a.point.1 v.b.point.1).mp List.mem_cons_self).2.1

/-- The tape heads are tested for exhaustion twice. Comparing nonempty
heads takes two endpoint reads, two column reads and a comparison.
Advancing costs one link read. A new descriptor needs one allocation,
a direction bit, a pointer to its held segment and a successor link. -/
inductive Weave : List Fwd → List Rev → List (Fwd ⊕ Rev) → ℕ → Prop where
  | done : Weave [] [] [] 2
  | front {p : Fwd} {ps : List Fwd} {qs : List Rev} {runs : List (Fwd ⊕ Rev)} {work : ℕ}
      (early : precedes p.a.point.1 qs) (tail : Weave ps qs runs work) :
      Weave (p::ps) qs (.inl p::runs) (12+work)
  | back {q : Rev} {ps : List Fwd} {qs : List Rev} {runs : List (Fwd ⊕ Rev)} {work : ℕ}
      (early : precedes q.a.point.1 ps) (tail : Weave ps qs runs work) :
      Weave ps (q::qs) (.inr q::runs) (12+work)

def records (ps : List (HeldSegment T G table)) := ps.flatMap (fun v => stored v.cells)
def fronts (runs : List (Fwd ⊕ Rev)) := runs.filterMap Sum.getLeft?
def backs (runs : List (Fwd ⊕ Rev)) := runs.filterMap Sum.getRight?

variable {runs : List (HeldSegment T G table ⊕ HeldSegment S K other)} {work : ℕ}

theorem Weave.split (run : Weave ps qs runs work) : fronts runs=ps ∧ backs runs=qs := by
  induction run with
  | done => exact ⟨rfl,rfl⟩
  | front _ _ ih => exact ⟨congrArg (_::·) ih.1,ih.2⟩
  | back _ _ ih => exact ⟨ih.1,congrArg (_::·) ih.2⟩

theorem Weave.account (run : Weave ps qs runs work) :
    work=12*(ps.length+qs.length)+2 ∧ runs.length=ps.length+qs.length := by
  induction run with
  | done => exact ⟨rfl,rfl⟩
  | front _ _ ih | back _ _ ih =>
    simp only [List.length_cons]
    constructor <;> omega

theorem reverses (w : Strip e f x y) (low : Below S T e.point.1 f.point.1) :
    Ioo e.point.1 f.point.1 ⊆ reverseZone T S K := by
  intro t mt
  have mem : (t,roof (UpperChain B) t)∈upperClosure B :=
    closure_iff_roof.mpr ⟨w.swapped.span (Ioo_subset_Icc_self mt),le_rfl⟩
  rw [discretize_exact] at mem
  exact (closure_iff_roof.mp (mem_clippedRegion.mp mem).1).2.trans_lt (low _ mt)

end Seeding

end DCH.Merger
