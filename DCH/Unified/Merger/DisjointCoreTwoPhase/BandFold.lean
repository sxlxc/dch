module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ArchivePlan
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
open DCH.Merger

variable {S T : Finset Point} {H : Finset Shortcut}
local notation "B" => SiteBand S T H
local notation "E" => EdgeEquality S T H

/-- Scan the archive stack from right to left. The only pending endpoint
needed for fusion is the right equality of a band beginning at a cut. -/
def pendingEnd : List B → Option E
  | .reversed (.cut _) (.equality e) :: _ => some e
  | _ => none

def visible (bs : List B) := bs.filter fun b => !b.fringe

def pushBand (b : B) (acc : Option E × List B) : Option E × List B :=
  match b.normalize with
  | .ordinary a => (none,.ordinary a :: acc.2)
  | .reversed (.cut _) (.cut _) => acc
  | .reversed (.cut _) (.equality e) => (some e,acc.2)
  | .reversed (.equality e) (.equality f) => (none,.reversed (.equality e) (.equality f) :: acc.2)
  | .reversed (.equality e) (.cut _) =>
    match acc.1 with
    | none => (none,acc.2)
    | some f => (none,.reversed (.equality e) (.equality f) :: acc.2)

def scanBands (stack : List B) := stack.foldl (fun a b => pushBand b a) (none,[])

theorem pushBand_spec (b : B) (tail : List B) :
    pushBand b (pendingEnd tail,visible tail) =
      (pendingEnd (SiteBand.put b.normalize tail),visible (SiteBand.put b.normalize tail)) := by
  unfold pushBand
  generalize b.normalize = x
  cases x with
  | ordinary => rfl
  | reversed l r =>
    cases r with
    | equality => cases l <;> rfl
    | cut =>
      cases tail with
      | nil => cases l <;> rfl
      | cons y ys =>
        cases y with
        | ordinary => cases l <;> rfl
        | reversed a b => cases a <;> cases b <;> cases l <;> rfl

theorem scanBands_spec (raw : List B) :
    scanBands raw.reverse = (pendingEnd (SiteBand.fuse raw),ArchiveWindow.interiorBands raw) := by
  induction raw with
  | nil => rfl
  | cons b bs ih =>
    rw [List.reverse_cons,scanBands,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [← scanBands,ih]
    exact pushBand_spec b (SiteBand.fuse bs)

/-- Even in the middle of a longer reversed run, deleting both temporary
cuts changes neither the contact awaiting a partner nor the output. -/
theorem erase_cuts (before after : List B) (l r : ℝ) :
    ArchiveWindow.interiorBands (before ++ .reversed (.cut l) (.cut r) :: after) =
      ArchiveWindow.interiorBands (before ++ after) := by
  have eq : scanBands (before ++ .reversed (.cut l) (.cut r) :: after).reverse =
      scanBands (before ++ after).reverse := by
    simp only [scanBands,List.reverse_append,List.reverse_cons,List.foldl_append,
      List.foldl_cons,List.foldl_nil]
    rfl
  rw [scanBands_spec,scanBands_spec] at eq
  exact (Prod.mk.inj eq).2

end DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
