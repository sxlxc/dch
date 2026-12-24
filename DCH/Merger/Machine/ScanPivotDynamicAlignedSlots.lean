module

public import DCH.Merger.Machine.ScanPivotDynamicSituated
import Mathlib.Tactic

/-! The retained searches of a whole book are paired positionally with their descriptors. This is preserved by the two link changes at detachment. Payload-only output creates no deferred splitters. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open OracleArray Overlay Historical
open scoped Classical


namespace Gaps
open ReversePatch ReverseWing
variable {D : Type} {R : SearchSlot → D → Prop}
  {slots rest : Tape} {xs ys : List D}

theorem combine_slots (a : List.Forall₂ R slots xs) (b : List.Forall₂ R rest ys) :
    List.Forall₂ R (slots++rest) (xs++ys) := by
  induction a with
  | nil => exact b
  | cons first _ ih => exact .cons first ih

theorem detach_slots (both : List.Forall₂ R (slots++rest) (xs++ys))
    (len : slots.length=xs.length) :
    List.Forall₂ R slots xs ∧ List.Forall₂ R rest ys := by
  induction slots generalizing xs with
  | nil => cases xs with | nil => exact ⟨.nil,both⟩ | cons => contradiction
  | cons t more ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases both with
      | cons first tail =>
        obtain ⟨a,b⟩ := ih tail (Nat.succ.inj len)
        exact ⟨.cons first a,b⟩

def plain : SearchToken → Prop
  | .numeric .. => True
  | .gap .. => False

def Plain (slots : Tape) := ∀t∈slots,plain t.2.2.1

theorem combine_plain (a : Plain slots) (b : Plain rest) : Plain (slots++rest) := by
  intro t mem
  exact (List.mem_append.mp mem).elim (a t) (b t)

variable {S T : Finset Point} {G : Finset Shortcut} {p q : SiteEnd S T G}
  {table : CandidateTable S} {sites : HeldSites table p q} {bands : List (StoredBand S T G)}

theorem plain_cells (kept : KeptPayloads table bands sites) : Plain (tokens sites) := by
  induction kept with
  | nil => exact fun _ h => by cases h
  | cons arc _ ih =>
    intro t mem
    rcases List.mem_cons.mp mem with rfl|tail
    · trivial
    · exact ih _ tail

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
