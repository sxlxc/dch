module

public import DCH.Merger.Machine.ScanSavedLedger
public import DCH.Merger.ReestablishWindowPair
import Mathlib.Tactic

/-! Restore the exact sequence of saved splitters through fusion and the reversed margins. The numeric states and endpoint flags determine the whole reopening credit. -/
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

def reopenCredit (z : SearchSlot) : ℕ :=
  match z.2.2.1 with
  | .numeric n _ st =>
    let base := SplitArray.potential n+4*n+4
    if z.2.2.2.1.crossing || z.2.2.2.2.crossing then base else base-searchSpent st.moves
  | .gap .. => 0

theorem Sites.slot_credit (front : Sites table x y) :
    (front.slots.map reopenCredit).sum=front.energy := by
  induction front with
  | done => rfl
  | @step i j k c tail ih =>
    rw [slots,energy]
    cases c with
    | forward _ _ arc =>
      rw [Cell.save,List.map_cons,List.sum_cons,ih,Cell.energy,Archived.cell_energy]
      cases i <;> cases j <;> rfl
    | reverse =>
      rw [Cell.save,Cell.energy,zero_add,ih]

theorem BandMargins.pairs (m : BandMargins S T G) :
    (m.close raw).flatMap SiteBand.pair=raw.flatMap SiteBand.pair := by
  rw [BandMargins.close,SiteBand.fuse_pairs,List.flatMap_append,List.flatMap_append]
  unfold BandMargins.front BandMargins.back
  cases m.left <;> cases m.right <;> simp [SiteBand.pair]

theorem Sites.restore_tokens {p q : New} (s : Sites table p q) {w : ℕ}
    (archive : Ledger table (s.bands.flatMap SiteBand.pair) w) :
    ∃ out : Sites table p q, out.bands=s.bands ∧ out.selected=s.selected ∧ out.energy=w ∧ out.slots=archive.slots := by
  induction s generalizing w with
  | done p =>
    cases archive
    exact ⟨.done p,rfl,rfl,rfl,rfl⟩
  | @step p m q c tail ih =>
    cases c with
    | forward a b old sound width =>
      change Ledger table ((p,m)::tail.bands.flatMap SiteBand.pair) w at archive
      cases archive with
      | cons record rest =>
        obtain ⟨after_,eq,points,pay,tape⟩ := ih rest
        exact ⟨.step (.forward _ _ record sound width) after_,congrArg (_::·) eq,
          congrArg (selectionsAt _∪·) points,congrArg (record.cell.energy+·) pay,congrArg (_::·) tape⟩
    | reverse e f width old =>
      obtain ⟨after_,eq,points,pay,tape⟩ := ih archive
      exact ⟨.step (.reverse e f width old) after_,congrArg (_::·) eq,
        congrArg (selectionsAt (.equality e)∪·) points,by simpa [Sites.energy,Cell.energy] using pay,tape⟩

theorem Sites.load_tokens (front : Sites table x y) {w : Expanded s} (shape : ClosedFrom w raw front.bands)
    (book : SavedTape table raw credit xs) :
    ∃out : Sites table x y,out.bands=front.bands ∧ out.selected=front.selected ∧
      out.energy=credit ∧ out.slots=xs := by
  obtain ⟨m,eq,_⟩ := shape
  have same : SavedTape table front.bands credit xs := by
    unfold SavedTape at book ⊢
    rw [eq,m.pairs]
    exact book
  obtain ⟨records,rfl⟩ := same
  exact front.restore_tokens records

end DCH.Merger.Historical
