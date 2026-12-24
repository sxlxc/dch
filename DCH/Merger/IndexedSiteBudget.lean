module

public import DCH.Merger.GuardSiteCount
import Mathlib.Tactic

/-! Count an actual contiguous sequence of old records between the two
nearest surviving directional exits. Endpoint handles, including an
equality at either true source guard, are counted only once. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay GuardIndex
open scoped Classical
variable {S V T : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "C" => PointCertificate S V G
local notation "E" => EdgeEquality S V G
local notation "End" => SiteEnd S V G

def Sites.records {p q : End} : Sites table p q → List End
  | .done _ => []
  | .step (q:=u) _ tail => u :: tail.records

theorem Sites.record_range {p q : End} (s : Sites table p q) (z : End) (hz : z∈s.records) : p.point.1<z.point.1 ∧ z.point.1≤q.point.1 := by
  induction s with
  | done => cases hz
  | step cell tail ih =>
    rcases List.mem_cons.mp hz with rfl|later
    · exact ⟨cell.width,tail.order⟩
    · obtain ⟨lo,hi⟩ := ih later
      exact ⟨cell.width.trans lo,hi⟩

theorem Sites.nd_records {p q : End} (s : Sites table p q) : s.records.Nodup := by
  induction s with
  | done => simp [Sites.records]
  | @step p q r cell tail ih => exact List.nodup_cons.mpr ⟨fun h => (tail.record_range q h).1.false,ih⟩

theorem Sites.record_count {p q : End} (s : Sites table p q) : s.records.length=s.cuts.length := by
  induction s with
  | done => rfl
  | step _ _ ih => exact congrArg (·+1) ih

theorem end_uniq (L : Finset End) (x : ℝ) : (L.filter fun z => z.point.1=x).card≤1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  exact SiteEnd.column_injective ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)

theorem Sites.twenty_four {p q : End} (s : Sites table p q) {v : SpliceView} (edit : v.Valid V T) {l r : Point}
    (left : v.leftEnd=some l) (right : v.rightEnd=some r) (Q : Finset C) (X : Finset E)
    (indexed : ∀ z∈s.records, z∈ends Q X) (a : Nearest false Q X p l.1 ∨ l.1≤p.point.1) (b : Nearest true Q X q r.1 ∨ q.point.1≤r.1)
    (cuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V)) (gp : GeneralPosition (V∪S : Finset Point)) (dis : Disjoint V S)
    (sep : (G : Set Shortcut).PairwiseDisjoint (fun h => h.extent (upperClosure V))) (apart : (Q : Set C).PairwiseDisjoint PointCertificate.interval) :
    s.cuts.length≤24 := by
  let all := ends Q X
  let lo := all.filter fun z => key false z.point.1∈Ioo (key false p.point.1) (key false l.1)
  let hi := all.filter fun z => key true z.point.1∈Ioo (key true q.point.1) (key true r.1)
  let atCol (x : ℝ) := all.filter fun z => z.point.1=x
  let certs := (Q.filter fun c => c.origin.1∈Icc l.1 r.1).image SiteEnd.selected
  let contacts := (X.filter fun e => e.point.1∈Ioo l.1 r.1).image SiteEnd.equality
  have lSmall : lo.card≤2 := by
    rcases a with h|h
    · exact near_ends false h apart
    · simp [lo,key,Ioo_eq_empty_of_le h]
  have rSmall : hi.card≤2 := by
    rcases b with h|h
    · exact near_ends true h apart
    · simp [hi,key,Ioo_eq_empty_of_le (neg_le_neg h)]
  have nCert : certs.card≤13 := Finset.card_image_le.trans (thirteen_selected edit left right Q sep apart)
  have nEq : contacts.card≤4 := Finset.card_image_le.trans (four_equalities edit left right X cuts gp dis)
  have sub : s.records.toFinset⊆lo∪hi∪atCol l.1∪atCol r.1∪certs∪contacts∪{q} := by
    intro z hz
    have mem := List.mem_toFinset.mp hz
    have ent := indexed z mem
    obtain ⟨early,late⟩ := s.record_range z mem
    simp only [Finset.mem_union,Finset.mem_singleton]
    by_cases fin : z.point.1=q.point.1
    · exact .inr (SiteEnd.column_injective fin)
    left
    have lt := lt_of_le_of_ne late fin
    by_cases low : z.point.1<l.1
    · exact .inl (.inl (.inl (.inl (.inl (Finset.mem_filter.mpr ⟨ent,early,low⟩)))))
    by_cases high : r.1<z.point.1
    · exact .inl (.inl (.inl (.inl (.inr (Finset.mem_filter.mpr ⟨ent,by simp [key,lt,high]⟩)))))
    by_cases atL : z.point.1=l.1
    · exact .inl (.inl (.inl (.inr (Finset.mem_filter.mpr ⟨ent,atL⟩))))
    by_cases atR : z.point.1=r.1
    · exact .inl (.inl (.inr (Finset.mem_filter.mpr ⟨ent,atR⟩)))
    have inRange : z.point.1∈Ioo l.1 r.1 := ⟨lt_of_le_of_ne (le_of_not_gt low) (Ne.symm atL),lt_of_le_of_ne (le_of_not_gt high) atR⟩
    cases z with
    | equality e =>
      have m : e∈X := by simpa [ends] using ent
      exact .inr (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨m,inRange⟩))
    | selected c => exact .inl (.inr (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨selected_mem ent,Ioo_subset_Icc_self inRange⟩)))
  have n := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup s.nd_records,s.record_count] at n
  have := Finset.card_union_le lo hi
  have := Finset.card_union_le (lo∪hi) (atCol l.1)
  have := Finset.card_union_le (lo∪hi∪atCol l.1) (atCol r.1)
  have := Finset.card_union_le (lo∪hi∪atCol l.1∪atCol r.1) certs
  have := Finset.card_union_le (lo∪hi∪atCol l.1∪atCol r.1∪certs) contacts
  have end_ := Finset.card_union_le (lo∪hi∪atCol l.1∪atCol r.1∪certs∪contacts) {q}
  have lCol : (atCol l.1).card≤1 := end_uniq all _
  have rCol : (atCol r.1).card≤1 := end_uniq all _
  simp only [Finset.card_singleton] at end_; omega

end DCH.Merger.Historical
