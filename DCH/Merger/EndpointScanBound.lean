module

public import DCH.Merger.DispatchExpenses
import Mathlib.Tactic

/-! The scans started at inverted guards visit only facing columns and
inner vertices which lie on the outside of the current facing roof. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay
open scoped Classical
variable {S U : Finset Point}

def invertedColumns (S U : Finset Point) (l r : ℝ) := (UpperChain S).countP fun z =>
  decide (z.1∈Ioo l r ∧ roof (UpperChain U) z.1<roof (UpperChain S) z.1)

def endpointColumns (S U : Finset Point) (l r : ℝ) := openColumns (UpperChain U) l r+invertedColumns S U l r

theorem endpointColumns_mono {l r a b : ℝ} (left : l ≤ a) (right : b ≤ r) : endpointColumns S U a b  ≤  endpointColumns S U l r := by
  apply Nat.add_le_add <;> apply List.countP_mono_left <;> simp only [decide_eq_true_eq,mem_Ioo] <;> grind

theorem split_count {α : Type*} (L : List α) (key : α→ℝ) (test : α→Prop) (l m r : ℝ) (left : l ≤ m) (right : m ≤ r) :
    L.countP (fun z => decide (key z∈Ioo l m ∧ test z)) + L.countP (fun z => decide (key z∈Ioo m r ∧ test z))  ≤
      L.countP (fun z => decide (key z∈Ioo l r ∧ test z)) := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.countP_cons,decide_eq_true_eq,mem_Ioo]
    simp only [mem_Ioo] at ih
    split_ifs <;> first | omega | grind

theorem endpointColumns_split {l m r : ℝ} (left : l ≤ m) (right : m ≤ r) :
    endpointColumns S U l m+endpointColumns S U m r  ≤  endpointColumns S U l r := by
  have a := split_count (UpperChain U) Prod.fst (fun _ => True) l m r left right
  have b := split_count (UpperChain S) Prod.fst (fun z => roof (UpperChain U) z.1<roof (UpperChain S) z.1) l m r left right
  simp only [and_true] at a
  unfold endpointColumns openColumns invertedColumns
  omega

private theorem edge_list_count {L : List Edge} {l r : ℝ} (sorted : L.Pairwise Edge.Before)
    (range : ∀ e∈L, l ≤ e.r.1 ∧ e.l.1 ≤ r) : L.length ≤ counted false l r L+1 := by
  induction L with
  | nil => simp [counted]
  | cons e E ih =>
    obtain ⟨_,after⟩ := range e List.mem_cons_self
    have start := (range e List.mem_cons_self).1
    have sort := List.pairwise_cons.mp sorted
    by_cases high : e.r.1 ≤ r
    · have good : stopColumn false e ∈ Icc l r := ⟨start,high⟩
      rw [counted_cons good,List.length_cons]
      have := ih sort.2 (fun f h => range _ (.tail _ h))
      omega
    · cases E with
      | nil => simp
      | cons f fs =>
        have before := sort.1 f List.mem_cons_self
        have low := (range f (.tail _ List.mem_cons_self)).2
        exact (high ((before.elim LT.lt.le (fun eq => (congrArg Prod.fst eq).le)).trans low)).elim

private theorem charge_columns {l r a b : ℝ} (lo : l ≤ a) (hi : b ≤ r)
    (strict : ∀ x∈Ioo a b, roof (UpperChain U) x<roof (UpperChain S) x) :
    closedColumns (UpperChain S) a b+closedColumns (UpperChain U) a b  ≤  endpointColumns S U l r+4 := by
  have ac := closed_open_columns (UpperChain S) (upperChain_increasing S) a b
  have bc := closed_open_columns (UpperChain U) (upperChain_increasing U) a b
  have inn : openColumns (UpperChain S) a b ≤ invertedColumns S U l r := by
    apply List.countP_mono_left
    simp only [decide_eq_true_eq]
    exact fun z _ hz => ⟨⟨lo.trans_lt hz.1,hz.2.trans_le hi⟩,strict _ hz⟩
  have out : openColumns (UpperChain U) a b ≤ openColumns (UpperChain U) l r := by
    apply List.countP_mono_left
    simp only [decide_eq_true_eq]
    exact fun _ _ hz => ⟨lo.trans_lt hz.1,hz.2.trans_le hi⟩
  unfold endpointColumns; omega

theorem failed_end_scan {W : EdgeWindows S U} (tight : TightWindows W) {l r : ℝ} (wd : l ≤ r)
    (strict : ∀ x∈Ioo l r, roof (UpperChain U) x<roof (UpperChain S) x) :
    leftVisits W l r ≤ endpointColumns S U l r+9 ∧ rightVisits W l r ≤ endpointColumns S U l r+9 := by
  let win := W l r
  have n := edge_list_count (win.1.valid_ordered (upperChain_increasing S)).2 (tight _ _ wd).1
  have m := edge_list_count (win.2.valid_ordered (upperChain_increasing U)).2 (tight _ _ wd).2
  have a := win.1.counted_le false (a:=l) (b:=r) le_rfl le_rfl
  have b := win.2.counted_le false (a:=l) (b:=r) le_rfl le_rfl
  have cols := charge_columns le_rfl le_rfl strict
  have lbound := (scanInversion_cost l r win.1.middle win.2.middle).2.2
  have rbound := scanBackward_cost l r win.1.middle.reverse win.2.middle.reverse
  simp only [List.length_reverse] at rbound
  change (scanInversion l r win.1.middle win.2.middle).visits ≤ _ ∧ (scanBackward l r win.1.middle.reverse win.2.middle.reverse).visits ≤ _
  omega

theorem left_end_scan {W : EdgeWindows S U} (tight : TightWindows W) {l r : ℝ} {p : Point} (wd : l ≤ r)
    (col : p.1 ≤ r) (hit : (scanInversion l r (W l r).1.middle (W l r).2.middle).hit=some p)
    (strict : ∀ x∈Ioo l p.1, roof (UpperChain U) x<roof (UpperChain S) x) : leftVisits W l r ≤ endpointColumns S U l r+7 := by
  let win := W l r
  obtain ⟨va,oa⟩ := win.1.valid_ordered (upperChain_increasing S)
  obtain ⟨vb,ob⟩ := win.2.valid_ordered (upperChain_increasing U)
  have cost := inversion_visited l r win.1.middle win.2.middle oa ob va vb
    (fun e h => ((tight _ _ wd).1 _ h).1) (fun e h => ((tight _ _ wd).2 _ h).1) hit
  have a := win.1.counted_le false (a:=l) (b:=p.1) le_rfl le_rfl
  have b := win.2.counted_le false (a:=l) (b:=p.1) le_rfl le_rfl
  have cols := charge_columns le_rfl col strict
  change (scanInversion l r win.1.middle win.2.middle).visits ≤ _; omega

theorem right_end_scan {W : EdgeWindows S U} (tight : TightWindows W) {l r : ℝ} {p : Point} (wd : l ≤ r)
    (col : l ≤ p.1) (hit : (scanBackward l r (W l r).1.middle.reverse (W l r).2.middle.reverse).hit=some p)
    (strict : ∀ x∈Ioo p.1 r, roof (UpperChain U) x<roof (UpperChain S) x) : rightVisits W l r ≤ endpointColumns S U l r+7 := by
  let win := W l r
  obtain ⟨va,oa⟩ := win.1.valid_ordered (upperChain_increasing S)
  obtain ⟨vb,ob⟩ := win.2.valid_ordered (upperChain_increasing U)
  have cost := backward_visited l r win.1.middle.reverse win.2.middle.reverse (List.pairwise_reverse.mpr oa) (List.pairwise_reverse.mpr ob)
    (by simpa using va) (by simpa using vb) (fun e h => ((tight _ _ wd).1 _ (List.mem_reverse.mp h)).2)
    (fun e h => ((tight _ _ wd).2 _ (List.mem_reverse.mp h)).2) hit
  have rev (L : List Edge) : counted true p.1 r L.reverse=counted true p.1 r L := by simp [counted,List.filter_reverse]
  rw [rev,rev] at cost
  have a := win.1.counted_le true (a:=p.1) (b:=r) le_rfl le_rfl
  have b := win.2.counted_le true (a:=p.1) (b:=r) le_rfl le_rfl
  have cols := charge_columns col le_rfl strict
  change (scanBackward l r win.1.middle.reverse win.2.middle.reverse).visits ≤ _; omega

end DCH.Merger
