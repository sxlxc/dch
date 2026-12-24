module

public import DCH.Merger.DirectPayment
public import DCH.Merger.StoredOrdinaryRepair
import Mathlib.Tactic

/-! Initialize a stable site from consecutive members of the actual
selected family. A previously empty splitter starts at the two protected
sentinels and must return a suspended bracket on a fully covered site. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay OracleArray
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut}
local notation "End" => SiteEnd S T H
local notation "C" => PointCertificate S T H

def StoredCell.Framed (tab : CandidateTable S) {p q : End} : StoredCell p q → Prop
  | .suspended p q s _ _ _ => CandidateFrame tab p.origin q.origin s.rows
  | .opened p q s _ _ _ => CandidateFrame tab p.point q.point s

def StoredCell.energy {p q : End} : StoredCell p q → ℕ
  | .suspended _ _ s .. => s.credit
  | .opened _ _ s .. => sliceCredit s

def StoredSites.Framed (tab : CandidateTable S) {p q : End} : StoredSites p q → Prop
  | .done _ => True
  | .step s t => s.Framed tab ∧ t.Framed tab

def StoredSites.energy {p q : End} : StoredSites p q → ℕ
  | .done _ => 0
  | .step s t => s.energy+t.energy

theorem CandidateTable.interval_size (t : CandidateTable S) (arr : ColumnArray (UpperChain S)) (p q : Point) :
    let a := t.interval arr p q
    a.handle.size+a.rest.keys.size ≤ arr.keys.size+1 := by
  let l := arr.right p.1
  let i := CandidateTable.firstInclusive arr (arr.index p.1) p.1
  let j := l.index q.1
  have ord := arr.index_bounds p.1
  have ord' := l.index_bounds q.1
  have left : l.keys.first=arr.index p.1 := rfl
  have right : l.keys.past=arr.keys.past := by
    change arr.keys.first+(arr.keys.past-arr.keys.first)=_
    have := arr.keys.ordered
    omega
  have lim : j ≤ arr.keys.past := right ▸ ord'.2
  have before : arr.index p.1 ≤ i+1 := by unfold i firstInclusive; split <;> first | split <;> omega | omega
  have eof : (l.right q.1).keys.past=arr.keys.past := by
    change l.keys.first+(l.keys.past-l.keys.first)=_
    have := l.keys.ordered
    omega
  change (j-i)+((l.right q.1).keys.past-j) ≤ (arr.keys.past-arr.keys.first)+1
  rw [eof]
  omega

theorem sliceCredit_upper {α} (s : Slice α) : sliceCredit s ≤ 7*s.size+4 := by
  unfold sliceCredit Slice.credit SplitArray.potential
  omega

/-- A selected-to-selected site comes from consecutive selected origins.
At an equality end only order and the two ranks are needed. -/
def SeedPair (Q : Finset C) (p q : End) := p.point.1 ≤ q.point.1 ∧ match p,q with
  | .selected a,.selected b => a.origin.1 < b.origin.1 ∧ a∈Q ∧ b∈Q ∧
      (∀ d∈Q, d.origin.1 ≤ a.origin.1 ∨ b.origin.1 ≤ d.origin.1) ∧
      (∀ v ∈ upperVertices S, v.1 ∈ Icc a.origin.1 b.origin.1 → v ∈ interior (clippedRegion (upperClosure T) H))
  | _,_ => True

inductive SeedCell (tab : CandidateTable S) (arr : ColumnArray (UpperChain S)) : {p q : End} → StoredCell p q → ℕ → Prop
  | equality (p q : End) (rows edge ord) :
      SeedCell tab arr (.opened p q (tab.interval arr p.point q.point).handle rows edge ord) 0
  | selected (a b : C) (rows : SliceRows (SiteEnd.selected a).point (SiteEnd.selected b).point (tab.interval arr a.origin b.origin).handle)
      (sep : a.right.1 < b.left.1) (pause : PayloadPause (PayloadQuery.fresh rows)) :
      SeedCell tab arr (.suspended a b pause.saved rows sep (PayloadQuery.fresh rows).bits) (PayloadQuery.fresh rows).answer.2

theorem initialize_cell (Q : Finset C) (maximal : PointCertificate.Maximal Q) (tab : CandidateTable S)
    (arr : ColumnArray (UpperChain S)) (p q : End) (pair : SeedPair Q p q)
    (lo : arr.Valid p.point.1) (hi : arr.Valid q.point.1) :
    ∃ (c : StoredCell p q) (w : ℕ), SeedCell tab arr c w ∧ c.Framed tab ∧
      w+c.energy ≤ 7*(tab.interval arr p.point q.point).handle.size+5 := by
  obtain ⟨ord,ok⟩ := pair
  have rows := tab.interval_correct arr p.point q.point ord lo hi
  have frame := CandidateFrame.start tab arr p.point q.point ord lo hi
  have cost := sliceCredit_upper (tab.interval arr p.point q.point).handle
  cases p with
  | equality e => exact ⟨_,_,.equality _ _ rows (.inl rfl) ord,frame,by simp only [StoredCell.energy,zero_add]; omega⟩
  | selected a =>
    cases q with
    | equality e => exact ⟨_,_,.equality _ _ rows (.inr rfl) ord,frame,by simp only [StoredCell.energy,zero_add]; omega⟩
    | selected b =>
      obtain ⟨width,ma,mb,neighbors,inside⟩ := ok
      have sep := MarkerGap.ordered_exits maximal ma mb width
      let f : PayloadQuery (.fresh (tab.interval arr a.origin b.origin).handle) (.selected a) (.selected b) := .fresh rows
      rcases f.dichotomy with ⟨pause⟩ | ⟨pivot⟩
      · obtain ⟨pause⟩ := pause
        refine ⟨_,_,.selected a b rows sep pause,frame,?_⟩
        have pay := pause.charge
        change f.answer.2+pause.saved.credit ≤ _
        apply pay.trans
        rw [PayloadState.fresh_credit]
        simp only [SiteEnd.point] at cost ⊢
        omega
      · obtain ⟨pivot⟩ := pivot
        let v := pivot.row
        obtain ⟨range,free,_,_⟩ := pivot.geometry rows
        obtain ⟨c,eq⟩ := PointCertificate.exists_at v.ray.vertex (inside _ v.ray.vertex (Ioo_subset_Icc_self range))
        have dirs := c.rays.directions_congr v.ray eq
        rcases neighbor_overlap maximal a b c neighbors with red|blue
        · have hit := (rightTest_iff a c).mpr red
          exact (free.1 ⟨_,rfl,by simpa only [rightShadowTest,dirs.1,eq] using hit⟩).elim
        · have hit := (leftTest_iff c b).mpr blue
          exact (free.2 ⟨_,rfl,by simpa only [leftShadowTest,dirs.2,eq] using hit⟩).elim

end DCH.Merger
