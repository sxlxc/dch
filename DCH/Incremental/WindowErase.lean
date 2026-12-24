module

public import DCH.Incremental.VisibilityMachine
public import DCH.Incremental.Range
import all Batteries.Recycling.RBTree.Basic
import Mathlib.Tactic

/-! The hidden records can be removed left to right without materializing
their list. Search for the first key strictly after the left survivor
and stop at the right survivor. This yields exactly the deletion order
of the verified functional insertion. -/
@[expose] public section
noncomputable section
namespace DCH.Incremental.WindowErase
open RBTree RBNode
abbrev Nbr := Merger.Neighbors

def lower (a : Option ℝ) (v : Nbr) := a.all (fun x => decide (x<key v))
def upper (a : Option ℝ) (v : Nbr) := a.all (fun x => decide (key v<x))
def first (l r : Option ℝ) (t : Tree) :=
  (boundary false (lower l) t).1.filter (upper r)

theorem lower_mono {a} {v w : Nbr} (le : key v≤key w) : lower a v=true → lower a w=true := by
  cases a with | none => simp [lower] | some x => simpa [lower] using (fun h : x<key v => h.trans_le le)

theorem upper_mono {a} {v w : Nbr} (le : key v≤key w) : upper a w=true → upper a v=true := by
  cases a with | none => simp [upper] | some x => simpa [upper] using (fun h : key w<x => le.trans_lt h)

structure Pending (l r : Option ℝ) (t : Tree) (todo : List Nbr) : Prop where
  wf : t.WF order
  sorted : todo.Pairwise (fun v w => key v<key w)
  members : ∀ v, v∈todo ↔ v∈t ∧ lower l v=true ∧ upper r v=true

theorem Pending.first_eq {l r t xs} (state : Pending l r t xs) : first l r t=xs.head? := by
  let ans := (boundary false (lower l) t).1
  have best : Best false (lower l) t ans := boundary_spec state.wf.out.1 false _
    (fun _ _ _ _ lt => lower_mono lt.le)
  cases xs with
  | nil =>
    cases e : ans with
    | none => change ans.filter _=_;simp [e]
    | some w =>
      obtain ⟨wm,lo⟩ := best.1 w (Option.mem_def.mpr e)
      have hi : upper r w=false := by
        cases eq : upper r w
        · rfl
        · exact False.elim (List.not_mem_nil ((state.members w).mpr ⟨wm,lo,eq⟩))
      change ans.filter _=_;simp [e,hi]
  | cons v vs =>
    obtain ⟨hit,lo,hi⟩ := (state.members v).mp (.head _)
    obtain ⟨w,found,le⟩ := best.2 v hit lo
    have weak : key w≤key v := le
    obtain ⟨wm,lw⟩ := best.1 w found
    have hw := upper_mono weak hi
    have mem := (state.members w).mpr ⟨wm,lw,hw⟩
    have eq : w=v := (List.mem_cons.mp mem).elim id (fun sub => False.elim (weak.not_gt ((List.pairwise_cons.mp state.sorted).1 w sub)))
    change ans.filter _=some v
    rw [Option.mem_def.mp found,eq]
    simp [hi]

theorem Pending.pop {l r t v vs} (state : Pending l r t (v::vs)) : Pending l r (remove t v).1 vs := by
  obtain ⟨wf,after,_⟩ := remove_spec state.wf v
  obtain ⟨first_,rest⟩ := List.pairwise_cons.mp state.sorted
  refine ⟨wf,rest,fun w => ?_⟩
  rw [after]
  constructor
  · intro wh
    obtain ⟨mem,lo,hi⟩ := (state.members w).mp (.tail _ wh)
    exact ⟨⟨mem,(first_ w wh).ne'⟩,lo,hi⟩
  · rintro ⟨⟨wm,ne⟩,lo,hi⟩
    exact (List.mem_cons.mp ((state.members w).mpr ⟨wm,lo,hi⟩)).resolve_left (fun e => ne (e ▸ rfl))

def endKey (side : Bool) (t : Tree) (p : Point) := (endRecord side t p).map key

private theorem before_end {t S p} (rep : Rep t S) (fresh : p∉S) {v : Nbr} (hv : v∈t) :
    lower (endKey true t p) v=true ↔ keep true p v=false := by
  have best := keep_best rep fresh true
  cases e : endRecord true t p with
  | none =>
    have no : keep true p v=false := by
      by_contra! h
      obtain ⟨w,found,_⟩ := best.2 v hv (by simpa using h)
      simp [endRecord] at e
      rw [e] at found;cases found
    simp [endKey,e,lower,no]
  | some a =>
    have found : a∈(boundary true (keep true p) t).1 := Option.mem_def.mpr e
    have ⟨am,keepA⟩ := best.1 a found
    simp only [endKey,e,Option.map_some,lower,Option.all_some,decide_eq_true_eq]
    constructor
    · intro lt
      by_contra! kept
      obtain ⟨b,f,le⟩ := best.2 v hv (by simpa using kept)
      have same := Option.some.inj ((Option.mem_def.mp f).symm.trans e)
      subst b;exact lt.not_ge le
    · intro no
      by_contra! le
      have cv := (keep_iff rep fresh true am).mp keepA
      have fail := (keep_iff rep fresh true hv)
      by_cases eq : key v=key a
      · have same : v=a := rep.wf.out.1.unique hv am (compare_eq_iff_eq.mpr eq)
        simp_all
      · have lt := lt_of_le_of_ne le eq
        have yes := fail.mpr ⟨lt.trans cv.1,surviving_left (rep.valid _ hv).vertex cv.2 lt cv.1⟩
        simp_all

private theorem after_end {t S p} (rep : Rep t S) (fresh : p∉S) {v : Nbr} (hv : v∈t) :
    upper (endKey false t p) v=true ↔ keep false p v=false := by
  have best := keep_best rep fresh false
  cases e : endRecord false t p with
  | none =>
    have no : keep false p v=false := by
      by_contra! h
      obtain ⟨w,found,_⟩ := best.2 v hv (by simpa using h)
      simp [endRecord] at e
      rw [e] at found;cases found
    simp [endKey,e,upper,no]
  | some a =>
    have found : a∈(boundary false (keep false p) t).1 := Option.mem_def.mpr e
    have ⟨am,keepA⟩ := best.1 a found
    simp only [endKey,e,Option.map_some,upper,Option.all_some,decide_eq_true_eq]
    constructor
    · intro lt
      by_contra! kept
      obtain ⟨b,f,le⟩ := best.2 v hv (by simpa using kept)
      have same := Option.some.inj ((Option.mem_def.mp f).symm.trans e)
      subst b;exact lt.not_ge le
    · intro no
      by_contra! le
      have cv := (keep_iff rep fresh false am).mp keepA
      have fail := (keep_iff rep fresh false hv)
      by_cases eq : key a=key v
      · have same : a=v := rep.wf.out.1.unique am hv (compare_eq_iff_eq.mpr eq)
        simp_all
      · have lt := lt_of_le_of_ne le eq
        have yes := fail.mpr ⟨cv.1.trans lt,surviving_right (rep.valid _ hv).vertex cv.2 lt cv.1⟩
        simp_all

theorem pending {t S p} (rep : Rep t S) (fresh : p∉S) :
    Pending (endKey true t p) (endKey false t p) t (obsolete p t).1 := by
  rw [obsolete_spec rep fresh]
  refine ⟨rep.wf,(rep.wf.out.1.toList_sorted.imp (fun h => compare_lt_iff_lt.mp h.1)).filter _,?_⟩
  intro v
  simp only [List.mem_filter,mem_toList,Bool.not_eq_true',Bool.or_eq_false_iff]
  apply and_congr_right
  intro hv
  rw [before_end rep fresh hv,after_end rep fresh hv]

end DCH.Incremental.WindowErase
