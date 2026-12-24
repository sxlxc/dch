module

public import DCH.Merger.ArchiveLedger
import Mathlib.Tactic

/-! Rebuild the typed archive from the actual saved forward records.
Fusing adjacent reversed fragments preserves these records in order. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay
variable {S T : Finset Point} {H : Finset Shortcut}
local notation "End" => SiteEnd S T H
local notation "B" => SiteBand S T H

theorem SiteBand.fuse_pairs (xs : List B) : (fuse xs).flatMap SiteBand.pair=xs.flatMap SiteBand.pair := by
  have keep (c : B) (G : List B) : (put c G).flatMap SiteBand.pair=c.pair++G.flatMap SiteBand.pair := by
    unfold put
    split <;> simp [pair]
  have norm (c : B) : c.normalize.pair=c.pair := by cases c with | ordinary b => cases b <;> rfl | reversed => rfl
  induction xs with
  | nil => rfl
  | cons b xs ih => exact (keep b.normalize (fuse xs)).trans (by rw [norm,ih]; rfl)

namespace Historical
variable {table : CandidateTable S}

theorem Sites.restore {p q : End} (s : Sites table p q) {w : ℕ}
    (archive : Ledger table (s.bands.flatMap SiteBand.pair) w) :
    ∃ out : Sites table p q, out.bands=s.bands ∧ out.selected=s.selected ∧ out.energy=w := by
  induction s generalizing w with
  | done p =>
    cases archive
    exact ⟨.done p,rfl,rfl,rfl⟩
  | @step p m q c tail ih =>
    cases c with
    | forward a b old sound width =>
      change Ledger table ((p,m)::tail.bands.flatMap SiteBand.pair) w at archive
      cases archive with
      | cons record rest =>
        obtain ⟨after_,eq,points,pay⟩ := ih rest
        exact ⟨.step (.forward _ _ record sound width) after_,congrArg (_::·) eq,
          congrArg (selectionsAt _∪·) points,congrArg (record.cell.energy+·) pay⟩
    | reverse e f width old =>
      obtain ⟨after_,eq,points,pay⟩ := ih archive
      exact ⟨.step (.reverse e f width old) after_,congrArg (_::·) eq,
        congrArg (selectionsAt (.equality e)∪·) points,by simpa [Sites.energy,Cell.energy] using pay⟩

theorem Account.restored {V U : Finset Point} {K : Finset Shortcut} {W : EdgeWindows S U}
    {p q : SiteEnd S V K} {ss : Sites table p q} {arr a F z es} {pass : Pass (T:=T) (H:=H) W ss a arr F}
    (cost : Account W pass z es) {l r : End} (next : Sites table l r) (shape : next.bands=SiteBand.fuse F) :
    ∃ ready : Sites table l r, ready.bands=SiteBand.fuse F ∧ ready.selected=next.selected ∧ ready.energy=z.saved := by
  obtain ⟨state⟩ := cost.savedCredit
  have eq : next.bands.flatMap SiteBand.pair=F.flatMap SiteBand.pair := shape ▸ SiteBand.fuse_pairs F
  obtain ⟨out,repr,marks,pay⟩ := next.restore (eq ▸ state)
  exact ⟨out,repr.trans shape,marks,pay⟩

end Historical
end DCH.Merger
