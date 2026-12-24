module

public import DCH.Merger.RetainedTokens
import Mathlib.Tactic

/-! Install the saved tape in the exact window of the publication proof. Both untouched wings, the entire opposite archive, selection set and cost are preserved. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay GuardIndex OracleArray
open scoped Classical
variable {S V T : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S}
  {oldTab : CandidateTable V} {rows : CandidateTable T} {v : SpliceView} {l r : Point}
local notation "Old" => SiteEnd S V G
local notation "New" => SiteEnd S T G
local notation "U" => discretize T G
variable {a b p q : SiteEnd S V G} {all : Sites table a b} {s : all.Local p q}
  {x y : SiteEnd S T G} {raw : List (SiteBand S T G)} {xs : List SearchSlot}
  {credit : ℕ} {prior : Opposite (K:=K) oldTab all.bands}

theorem Opposite.change_bands {before after : List (SiteBand S T G)}
    (r : Opposite (K:=K) rows before) (same : after=before) :
    ∃d : Opposite (K:=K) rows after,d.blocks=r.blocks ∧ d.energy=r.energy ∧
      d.selections=r.selections := by
  subst after
  exact ⟨r,rfl,rfl,rfl⟩

variable {blocks : List (HeldSegment S K rows)} {marks : Finset Point}
  {counted weight : ℕ} {fee : ℕ → ℕ}

theorem WindowResult.install
    (out : WindowResult v s prior rows l r raw blocks marks credit counted fee weight)
    (saved : SavedTape table raw credit xs) :
    ∃next : WindowResult v s prior rows l r raw blocks marks credit counted fee weight,
      next.patch.window.live.slots=xs := by
  let win := out.patch.window
  obtain ⟨mid,bands,sel,energy,slots⟩ := Sites.load_tokens win.live out.closed saved
  let full := win.before.append (mid.append win.after)
  have repr : full.bands=out.forward.bands := by
    unfold full
    conv => rhs; rw [win.same]
    rw [Sites.append_bands,Sites.append_bands,Sites.append_bands,Sites.append_bands,bands]
  have points : full.selected=out.forward.selected := by
    unfold full
    conv => rhs; rw [win.same]
    rw [Sites.append_selected,Sites.append_selected,Sites.append_selected,Sites.append_selected,sel]
  have cost : full.energy=s.before.energy+credit+s.after.energy := by
    have old := out.patch.old.energies
    have left : win.before.energy=s.before.energy := by
      rw [←Sites.slot_credit,show win.before.slots=_ from out.patch.prefixSlots,Sites.slot_credit]
      exact old.1
    have right : win.after.energy=s.after.energy := by
      rw [←Sites.slot_credit,show win.after.slots=_ from out.patch.suffixSlots,Sites.slot_credit]
      exact old.2
    unfold full
    rw [Sites.append_energy,Sites.append_energy,left,right,energy,Nat.add_assoc]
  have small : mid.records.length≤raw.length+2 := by
    rw [mid.records_bands,bands,←win.live.records_bands]
    exact out.patch.count
  let patch : ArchivePatch s full raw.length :=
    ⟨out.patch.old,_,_,⟨win.before,mid,win.after,rfl⟩,
     out.patch.lowColumn,out.patch.highColumn,out.patch.lowOwner,out.patch.highOwner,
     out.patch.initial,out.patch.prefixKeys,out.patch.suffixKeys,
     out.patch.prefixSlots,out.patch.suffixSlots,small⟩
  obtain ⟨rev,hb,he,hs⟩ := Opposite.change_bands out.reverse repr
  refine ⟨⟨out.start,out.stop_,full,rev,out.work,out.selected,out.source,
    points.trans out.marks,?_,?_,cost,?_,?_,patch,out.bracket,out.reached,?_,?_⟩,slots⟩
  · rw [hb];exact out.trace
  · rw [hb];exact out.within
  · rw [hs];exact out.kept
  · rw [hs];exact out.survived
  · change ClosedFrom out.patch.old raw mid.bands
    rw [bands];exact out.closed
  · rw [points,he,hs]
    exact out.paid

end DCH.Merger.Historical
