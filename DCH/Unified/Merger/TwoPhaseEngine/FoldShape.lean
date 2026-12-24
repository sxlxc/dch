module
public import DCH.Unified.Merger.TwoPhaseEngine.EngineCounts
public import DCH.Unified.Merger.TwoPhaseEngine.Thread
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical


open Fusion ArchiveWindow Exchange
namespace Second
variable {S T U : Finset Point} {H L : Finset Shortcut} {tab : CandidateTable T}
  {τ : Params} {bs : List (SiteBand S T H)} {sta edit : List SiteData}
local notation "B" => SiteBand S T H

def Whole : B → Prop
  | .ordinary (.normal ..) | .reversed (.equality _) (.equality _) => True
  | _ => False

private theorem push_whole (b : B) (a : Option (EdgeEquality S T H) × List B)
    (h : ∀ z ∈ a.2, Whole z) : ∀ z ∈ (pushBand b a).2, Whole z := by
  rcases a with ⟨p,xs⟩
  cases b with
  | ordinary b =>
    cases b <;> intro z m <;> rcases List.mem_cons.mp m with rfl|rest <;> first | trivial | exact h _ rest
  | reversed l r =>
    cases l <;> cases r <;> cases p <;> first
      | exact h
      | intro z m; rcases List.mem_cons.mp m with rfl|rest
        · trivial
        · exact h _ rest

theorem interior_whole (raw : List B) : ∀ z ∈ interiorBands raw, Whole z := by
  have loop (xs : List B) (a : Option (EdgeEquality S T H) × List B)
      (h : ∀ z ∈ a.2, Whole z) : ∀ z ∈ (xs.foldl (fun v x => pushBand x v) a).2, Whole z := by
    induction xs generalizing a with
    | nil => exact h
    | cons x xs ih => exact ih _ (push_whole _ _ h)
  have ok : ∀ z ∈ (scanBands raw.reverse).2, Whole z := loop _ (none,[]) (by simp)
  rw [scanBands_spec] at ok
  exact ok

theorem opposite_point (cuts : ∀ h ∈ H, h.Local (upperClosure S) (upperClosure T))
    (e : EdgeEquality S T H) (a : EdgeEquality T S L) (col : a.point.1 = e.point.1) :
    a.point = e.point := by
  have front := (front_unchanged cuts e.inner).mp e.facing
  have inner := a.span_pair a (x:=a.point.1) ⟨le_rfl,le_rfl⟩
  have mem := (isClosed_upperClosure T).closure_eq ▸ front.1
  apply Prod.ext col
  rw [a.height,col]
  rw [col] at inner
  exact le_antisymm (le_of_not_gt fun h => front.2 (interior_iff_roof.mpr ⟨inner,h⟩))
    (closure_iff_roof.mp mem).2

theorem aligned_size {p q : SiteEnd T S L} {cells : HeldSites tab p q}
    (h : aligned τ cells edit) : (stored cells).length = edit.length := by
  induction cells generalizing edit with
  | done => rw [show edit = [] from h];rfl
  | step _ _ ih =>
    cases edit with
    | nil => exact h.elim
    | cons z zs => exact congrArg Nat.succ (ih h.2.2.2)

end Second

end DCH.Unified.Merger.TwoPhaseEngine
