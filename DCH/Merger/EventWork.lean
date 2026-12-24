module

public import DCH.Merger.VisitedColumns
import Mathlib.Tactic

/-! Local scan budgets on tight construction-site windows. Tests at the two
boundary columns cost a constant even when they coincide with vertices or
with the final singleton edge. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay

variable {S T U : Finset Point} {H : Finset Shortcut}
local notation "A" => UpperChain S
local notation "D" => UpperChain U

def closedColumns (L : List Point) (lo hi : ℝ) := L.countP (fun p => decide (p.1 ∈ Icc lo hi))
def openColumns (L : List Point) (lo hi : ℝ) := L.countP (fun p => decide (p.1 ∈ Ioo lo hi))

private theorem count_single (L : List Point) (ord : L.Pairwise fun a b => a.1 < b.1) (x : ℝ) :
    L.countP (fun a => decide (a.1=x)) ≤ 1 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨early,pair⟩ := List.pairwise_cons.mp ord
    by_cases eq : a.1=x
    · have none : L.countP (fun a => decide (a.1=x)) = 0 := List.countP_eq_zero.mpr (by
        intro b hb
        simp only [decide_eq_true_eq]; exact (eq ▸ early b hb).ne')
      simp [eq,none]
    · simpa [List.countP_cons,eq] using ih pair

theorem closed_open_columns (L : List Point) (ord : L.Pairwise fun a b => a.1 < b.1) (lo hi : ℝ) :
    closedColumns L lo hi ≤ openColumns L lo hi + 2 := by
  have bounds (K : List Point) : closedColumns K lo hi ≤ openColumns K lo hi +
      K.countP (fun a => decide (a.1=lo)) + K.countP (fun a => decide (a.1=hi)) := by
    induction K with
    | nil => simp [closedColumns,openColumns]
    | cons a K ih =>
      simp only [openColumns,closedColumns,List.countP_cons,decide_eq_true_eq,mem_Icc,mem_Ioo] at ih ⊢
      split_ifs <;> grind
  have := bounds L; have := count_single L ord lo; have := count_single L ord hi; omega

private theorem edge_lefts (L : List Point) : (edges L).map Edge.l = L := by
  induction L using edges.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 a b L ih => rw [edges,List.map_cons,ih]

private theorem edge_rights (L : List Point) : (edges L).map Edge.r = L.tail ++ L.getLast?.toList := by
  induction L using edges.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 a b L ih => simp only [edges,List.map_cons,ih,List.tail_cons,List.getLast?_cons_cons,List.cons_append]

theorem edge_budget (b : Bool) (L : List Point) (lo hi : ℝ) :
    counted b lo hi (edges L) ≤ closedColumns L lo hi + 1 := by
  let test (p : Point) := decide (p.1 ∈ Icc lo hi)
  cases b with
  | true =>
    have eq := congrArg (List.countP test) (edge_lefts L)
    simp only [List.countP_map,Function.comp_def] at eq
    change ((edges L).filter (fun e => test e.l)).length ≤ L.countP test+1
    rw [←List.countP_eq_length_filter,eq]
    omega
  | false =>
    have eq := congrArg (List.countP test) (edge_rights L)
    simp only [List.countP_map,List.countP_append,Function.comp_def] at eq
    change ((edges L).filter (fun e => test e.r)).length ≤ L.countP test+1
    rw [←List.countP_eq_length_filter,eq]
    have tail := (L.tail_sublist.filter test).length_le
    rw [←List.countP_eq_length_filter,←List.countP_eq_length_filter] at tail
    cases L.getLast? <;> simp [List.countP_singleton] <;> (first | omega | split_ifs <;> omega)

theorem Overlay.Window.counted_le {L : List Point} {l r} (w : Window (edges L) l r) (back : Bool)
    {lo a b hi : ℝ} (left : lo ≤ a) (right : b ≤ hi) : counted back a b w.middle ≤ closedColumns L lo hi + 1 := by
  have sub : w.middle.Sublist (edges L) := by
    have incl : w.middle.Sublist (w.before++w.middle++w.after) := (List.sublist_append_right ..).trans (List.sublist_append_left ..)
    simpa only [←w.split] using incl
  apply le_trans ((sub.filter _).length_le : counted back a b w.middle ≤ counted back a b (edges L))
  apply le_trans _ (edge_budget back L lo hi)
  unfold counted
  rw [←List.countP_eq_length_filter,←List.countP_eq_length_filter]
  apply List.countP_mono_left
  simp only [decide_eq_true_eq]
  intro e _ h; exact ⟨left.trans h.1,h.2.trans right⟩

/-- All edges in a forward or backward cursor meet its requested interval.
`ColumnArray.range` constructs such cursors from the two numerical ranks. -/
def TightWindows (W : EdgeWindows S U) : Prop := ∀ l r, l ≤ r →
  (∀ e ∈ (W l r).1.middle, l ≤ e.r.1 ∧ e.l.1 ≤ r) ∧ (∀ e ∈ (W l r).2.middle, l ≤ e.r.1 ∧ e.l.1 ≤ r)

namespace PhaseEvent
local notation "Event" => PhaseEvent S T H

def work (W : EdgeWindows S U) : Event → ℕ
  | .selected lo hi v _ => (shoot (v.probe false) (W lo v.p.1).2.middle.reverse).tests +
      (shoot (v.probe true) (W v.p.1 hi).2.middle).tests
  | .inverted lo hi v _ _ =>
      (scanBackward lo v.p.1 (W lo v.p.1).1.middle.reverse (W lo v.p.1).2.middle.reverse).visits +
      (scanInversion v.p.1 hi (W v.p.1 hi).1.middle (W v.p.1 hi).2.middle).visits

def innerCharge (L : List Point) : Event → ℕ
  | .selected _ _ _ _ => 0
  | .inverted _ _ _ e f => openColumns L e.point.1 f.point.1

private theorem reversedCount (b : Bool) (l r : ℝ) (L : List Edge) : counted b l r L.reverse = counted b l r L := by simp [counted,List.filter_reverse]

theorem work_le (W : EdgeWindows S U) (tight : TightWindows W) (event : Event) (valid : event.Realized W)
    :
    event.work W ≤ 2*openColumns D event.low event.high + 2*event.innerCharge A + 14 := by
  cases event with
  | selected l r v c =>
    obtain ⟨eq,foundL,foundR,span⟩ := valid
    have sl : l ≤ v.p.1 := span.1
    have sr : v.p.1 ≤ r := span.2
    let L := (W l v.p.1).2
    let R := (W v.p.1 r).2
    have lo : c.left.1 ≤ v.p.1 := c.origin_mem.1.trans_eq (congrArg Prod.fst eq)
    have hi : v.p.1 ≤ c.right.1 := (congrArg Prod.fst eq).symm.le.trans c.origin_mem.2
    obtain ⟨vl,ol⟩ := L.valid_ordered (upperChain_increasing U)
    obtain ⟨vr,or'⟩ := R.valid_ordered (upperChain_increasing U)
    have boundL := shoot_visited (E := L.middle.reverse) true c.left.1 v.p.1 (by simpa using vl)
      (by simpa using List.pairwise_reverse.mpr ol) (fun e he => (tight _ _ sl).2 e (List.mem_reverse.mp he) |>.2)
      ⟨le_rfl,lo⟩ foundL
    have boundR := shoot_visited (E := R.middle) false v.p.1 c.right.1 vr or'
      (fun e he => ((tight _ _ sr).2 e he).1) ⟨hi,le_rfl⟩ foundR
    rw [reversedCount] at boundL
    have hL := L.counted_le true (a := c.left.1) le_rfl hi
    have hR := R.counted_le false lo (b := c.right.1) le_rfl
    have count := closed_open_columns D (upperChain_increasing U) c.left.1 c.right.1
    change _ + _ ≤ 2*openColumns D c.left.1 c.right.1+2*0+14
    change (shoot (v.probe false) L.middle.reverse).tests + (shoot (v.probe true) R.middle).tests ≤ _
    omega
  | inverted l r v e f =>
    have sl : l ≤ v.p.1 := valid.left.1.trans valid.left.2.le
    have sr : v.p.1 ≤ r := valid.right.1.le.trans valid.right.2
    let L := W l v.p.1
    let R := W v.p.1 r
    obtain ⟨va,oa⟩ := L.1.valid_ordered (upperChain_increasing S)
    obtain ⟨vb,ob⟩ := L.2.valid_ordered (upperChain_increasing U)
    obtain ⟨vc,oc⟩ := R.1.valid_ordered (upperChain_increasing S)
    obtain ⟨vd,od⟩ := R.2.valid_ordered (upperChain_increasing U)
    have tl := tight _ _ sl
    have tr := tight _ _ sr
    have costL := backward_visited l v.p.1 L.1.middle.reverse L.2.middle.reverse (List.pairwise_reverse.mpr oa)
      (List.pairwise_reverse.mpr ob) (by simpa using va) (by simpa using vb)
      (fun z hz => (tl.1 z (List.mem_reverse.mp hz)).2) (fun z hz => (tl.2 z (List.mem_reverse.mp hz)).2) valid.leftScan
    have costR := inversion_visited v.p.1 r R.1.middle R.2.middle oc od vc vd
      (fun z hz => (tr.1 z hz).1) (fun z hz => (tr.2 z hz).1) valid.rightScan
    rw [reversedCount,reversedCount] at costL
    have le := valid.left.2.le
    have ri := valid.right.1.le
    have a := L.1.counted_le true (a := e.point.1) le_rfl ri
    have b := L.2.counted_le true (a := e.point.1) le_rfl ri
    have c := R.1.counted_le false le (b := f.point.1) le_rfl
    have d := R.2.counted_le false le (b := f.point.1) le_rfl
    have a' := closed_open_columns A (upperChain_increasing S) e.point.1 f.point.1
    have b' := closed_open_columns D (upperChain_increasing U) e.point.1 f.point.1
    change (scanBackward l v.p.1 L.1.middle.reverse L.2.middle.reverse).visits + (scanInversion v.p.1 r R.1.middle R.2.middle).visits ≤
      2*openColumns D e.point.1 f.point.1+2*openColumns A e.point.1 f.point.1+14
    omega

end PhaseEvent
end DCH.Merger
