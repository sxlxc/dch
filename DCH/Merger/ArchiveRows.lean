module

public import DCH.Merger.ArchiveColumns
public import DCH.Merger.HeldSegments
public import DCH.Merger.IndexedSiteBudget

/-! Bound stored rows and the search credit of an individual cell.
A suspended join stores its two old handles and the intervening fresh keys. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ArchiveSpace
open Set Overlay OracleArray TreeSplitter Historical
open scoped Classical
variable {S V R : Finset Point} {G K : Finset Shortcut} {l x r : ℝ}

theorem joined_size {xs : List ℝ} (s : Closed ℝ xs) :
    joinedAnswerCredit (.pause s) ≤ 6*xs.length := by
  cases s with
  | empty => exact Nat.zero_le _
  | tree b _ _ =>
    change SplitArray.potential b.size ≤ _
    rw [b.size_ok]
    unfold SplitArray.potential
    omega
  | joined j =>
    have eq := congrArg List.length j.contents
    simp only [SplitterJoin.Blocks.items,List.length_append] at eq
    change SplitterJoin.blockPotential j.blocks ≤ _
    rw [SplitterJoin.blockPotential,j.blocks.left.size_ok,j.blocks.right.size_ok]
    unfold SplitArray.potential
    omega

def storedRows {p q : SiteEnd S V G} : StoredCell p q → ℕ
  | .suspended _ _ pay .. => pay.rows.size
  | .opened _ _ arr .. => arr.size

theorem stored_cost {p q : SiteEnd S V G} (c : StoredCell p q) (cover : S⊆R) :
    storedRows c≤columns R p.point.1 q.point.1+2 ∧ c.energy≤7*storedRows c+4 := by
  cases c with
  | suspended p q s rows _ _ =>
    refine ⟨rows_bound cover rows,?_⟩
    exact (Nat.sub_le _ (searchSpent s.state.moves)).trans (sliceCredit_upper s.rows)
  | opened p q s rows _ _ => exact ⟨rows_bound cover rows,sliceCredit_upper s⟩

variable {table : CandidateTable S} {p q : SiteEnd S V G}

def heldRows : HeldCell table p q → ℕ
  | .payload arc => storedRows arc.cell
  | .joined _ _ _ _ _ full .. => full.size

theorem held_cost (c : HeldCell table p q) (cover : S⊆R) :
    heldRows c≤columns R p.point.1 q.point.1+2 ∧ c.energy≤10*heldRows c+4 := by
  cases c with
  | payload arc =>
    obtain ⟨size,bill⟩ := stored_cost arc.cell cover
    refine ⟨size,bill.trans ?_⟩
    change 7*storedRows arc.cell+4≤10*storedRows arc.cell+4
    omega
  | joined p q read state sep full rows frame keys =>
    refine ⟨rows_bound cover rows,?_⟩
    have bound := joined_size state.splitter
    have counts := congrArg List.length keys
    rw [List.length_map,Slice.length_items] at counts
    simp only [HeldCell.energy,heldRows]
    omega

def heldVolume {p q : SiteEnd S V G} : HeldSites table p q → ℕ
  | .done _ => 0
  | .step c tail => 1+heldRows c+heldVolume tail

theorem held_total (s : HeldSites table p q) (cover : S⊆R)
    (ends : Encloses R S V p.point.1 q.point.1 G) :
    heldVolume s≤4*columns R p.point.1 q.point.1 ∧ s.energy≤34*columns R p.point.1 q.point.1 := by
  induction s with
  | done => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | @step a b c head tail ih =>
    have width := head.order.1
    have pos := occupied (ends b ⟨width.le,tail.order⟩) width
    have add := split R _ _ _ width.le tail.order
    obtain ⟨r,w⟩ := held_cost head cover
    obtain ⟨z,k⟩ := ih (fun u m => ends u ⟨width.le.trans m.1,m.2⟩)
    simp only [heldVolume,HeldSites.energy]
    omega

end DCH.Merger.ArchiveSpace
