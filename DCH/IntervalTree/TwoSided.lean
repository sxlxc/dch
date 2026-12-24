module

public import DCH.IntervalTree.Vertical
import Mathlib.Tactic

/-! Both endpoints of the feasible slope interval of an arbitrary query line.
A vertical check at one candidate (or at zero for two missing bounds)
distinguishes an empty interval from an unbounded one. Signed reflection
allows reuse of the proved rightward descent. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree
open Envelope Parametric Set Cslib.Algorithms.Lean

def reflectSlope (a : Point) : Point := (-a.1,a.2)

@[simp] theorem reflectSlope_twice (a : Point) : reflectSlope (reflectSlope a) = a := by
  simp [reflectSlope]

theorem reflected_active (S : Finset Point) (q : Point) (t : ℝ) :
    -t ∈ activity (S.image reflectSlope) (reflectSlope q) ↔ t ∈ activity S q := by
  have he (a : Point) : dual (reflectSlope a) (-t) = dual a t := by simp [reflectSlope,dual]
  constructor
  · intro h a ha
    simpa only [he] using h (reflectSlope a) (Finset.mem_image_of_mem _ ha)
  · intro h b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    simpa only [he] using h a ha

/-- The line is returned along with the bound; a missing line represents no
upper endpoint. -/
def upper (q : Point) : Option Point → WithTop ℝ
  | none => ⊤
  | some p => ↑(edgeSlope p q)

private theorem bound_found {S : Finset Point} {q : Point} (t : Index) (sec : SecondaryQuery)
    (ord : t.Ordered S univ) (cov : t.Covers S ∅ univ) (hf : (activity S q).Nonempty) :
    upper q (t.contact sec q none).ret = rightBound S q := by
  have hv := t.contact_value ord sec q hf none
  change value q (t.contact sec q none).ret = t.search q ⊤ at hv
  have val : upper q (t.contact sec q none).ret = value q (t.contact sec q none).ret := by
    cases he : (t.contact sec q none).ret with
    | none => rfl
    | some a =>
      have hx := (t.contact_line ord sec q hf none (by simp) a he).2
      simp [upper,value,lineBound,hx]
  rw [val,hv]
  rcases eq_or_ne (rightBound S q) ⊤ with h | h
  · rw [h]
    exact (search_unbounded t ord cov hf).mpr h
  · obtain ⟨b,he⟩ := WithTop.ne_top_iff_exists.mp h
    exact ((search_verify t ord cov).mpr ((rightBound_eq_iff hf).mp he.symm)).1.trans he

/-- On a feasible input, both sides are bounded precisely by the inequalities
tested by the two directed searches. -/
theorem activity_from_bounds {S : Finset Point} {q : Point} (hf : (activity S q).Nonempty) (x : ℝ) :
    x ∈ activity S q ↔ (↑x ≤ rightBound S q ∧
      ↑(-x) ≤ rightBound (S.image reflectSlope) (reflectSlope q)) := by
  refine ⟨fun hx => ⟨le_bound_of_active hx,le_bound_of_active ((reflected_active ..).mpr hx)⟩,?_⟩
  rintro ⟨hr,hl⟩
  obtain ⟨z,hz⟩ := hf
  rcases le_total z x with le | le
  · exact (active_after hz le).mpr hr
  · exact (reflected_active ..).mp ((active_after ((reflected_active ..).mpr hz) (neg_le_neg le)).mpr hl)

/-- A finite feasible interval carries original line identities at its ends.
Either side may be unbounded, and the two finite ends may coincide. -/
inductive IntervalAnswer
  | empty
  | interval (left right : Option Point)

def IntervalAnswer.region (q : Point) : IntervalAnswer → Set ℝ
  | .empty => ∅
  | .interval l r => {x | ↑x ≤ upper q r ∧ ↑(-x) ≤ upper (reflectSlope q) (l.map reflectSlope)}

/-- Read one finite endpoint, using zero when both bounds are missing. -/
def checkAt (q : Point) (l r : Option Point) : ℝ :=
  match r,l with
  | some a,_ => edgeSlope a q
  | none,some b => -edgeSlope b (reflectSlope q)
  | none,none => 0

theorem checkAt_active {S : Finset Point} {q : Point} (hf : (activity S q).Nonempty)
    {l r : Option Point} (hr : upper q r = rightBound S q)
    (hl : upper (reflectSlope q) l = rightBound (S.image reflectSlope) (reflectSlope q)) :
    checkAt q l r ∈ activity S q := by
  cases r with
  | some p => exact ((rightBound_eq_iff hf).mp hr.symm).1
  | none =>
    cases l with
    | none => exact (activity_from_bounds hf 0).mpr ⟨hr ▸ le_top,hl ▸ le_top⟩
    | some b =>
      obtain ⟨z,hz⟩ := hf
      have hm := ((rightBound_eq_iff ⟨-z,(reflected_active ..).mpr hz⟩).mp hl.symm).1
      apply (reflected_active ..).mp
      simpa [checkAt] using hm

/-- Two directed descents and one vertical verification. The reverse tree
indexes lines with negated slopes. -/
def queryInterval (forward reverse : Index) (sv : SecondaryVertical) (sd : SecondaryQuery) (q : Point) :
    TimeM ℕ IntervalAnswer := do
  let r ← forward.contact sd q none
  let l ← reverse.contact sd (reflectSlope q) none
  let ok ← forward.verify sv q (checkAt q l r)
  TimeM.tick 1
  return if ok then .interval (l.map reflectSlope) r else .empty

theorem queryInterval_correct {S : Finset Point} (forward reverse : Index)
    (ord : forward.Ordered S univ) (cov : forward.Covers S ∅ univ)
    (ord' : reverse.Ordered (S.image reflectSlope) univ)
    (cov' : reverse.Covers (S.image reflectSlope) ∅ univ) (sv : SecondaryVertical)
    (sd : SecondaryQuery) (q : Point) :
    ((queryInterval forward reverse sv sd q).ret).region q = activity S q ∧
      ((queryInterval forward reverse sv sd q).ret = .empty ↔ activity S q = ∅) := by
  let r := (forward.contact sd q none).ret
  let l := (reverse.contact sd (reflectSlope q) none).ret
  have flag := verify_iff forward sv q (checkAt q l r) ord cov (mem_univ _)
  by_cases hf : (activity S q).Nonempty
  · have hr := bound_found forward sd ord cov hf
    obtain ⟨z,hz⟩ := hf
    have hl := bound_found reverse sd ord' cov' ⟨-z,(reflected_active ..).mpr hz⟩
    have hpass := flag.mpr (checkAt_active ⟨z,hz⟩ hr hl)
    have out : (queryInterval forward reverse sv sd q).ret = .interval (l.map reflectSlope) r := by
      change (if (forward.verify sv q (checkAt q l r)).ret then IntervalAnswer.interval (l.map reflectSlope) r else IntervalAnswer.empty) = _
      rw [hpass]; rfl
    have double : (l.map reflectSlope).map reflectSlope = l := by cases l <;> simp
    rw [out]
    refine ⟨?_,by simp [show activity S q ≠ ∅ from (show (activity S q).Nonempty from ⟨z,hz⟩).ne_empty]⟩
    ext x
    change (↑x ≤ upper q r ∧ ↑(-x) ≤ upper (reflectSlope q) ((l.map reflectSlope).map reflectSlope)) ↔ _
    rw [double,show upper q r = _ from hr,show upper (reflectSlope q) l = _ from hl]
    exact (activity_from_bounds ⟨z,hz⟩ x).symm
  · have hem := Set.not_nonempty_iff_eq_empty.mp hf
    have hfail : (forward.verify sv q (checkAt q l r)).ret = false := by
      apply Bool.eq_false_iff.mpr
      exact fun h => hf ⟨_,flag.mp h⟩
    have out : (queryInterval forward reverse sv sd q).ret = .empty := by
      change (if (forward.verify sv q (checkAt q l r)).ret then IntervalAnswer.interval (l.map reflectSlope) r else IntervalAnswer.empty) = _
      rw [hfail]; rfl
    simp [out,hem,IntervalAnswer.region]

theorem queryInterval_cost (f r : Index) (sv : SecondaryVertical) (sd : SecondaryQuery) (q : Point)
    (V D : ℕ) (fv : ∀ x, f.Fits (fun B => (sv.query B x).time ≤ V))
    (fd : f.Fits (fun B => (sd.query B q).time ≤ D))
    (rd : r.Fits (fun B => (sd.query B (reflectSlope q)).time ≤ D)) :
    (queryInterval f r sv sd q).time ≤ f.queryBudget D + r.queryBudget D + f.queryBudget V + 2 := by
  have hf := f.contact_cost sd q none D fd
  have hr := r.contact_cost sd (reflectSlope q) none D rd
  have hv := f.vertical_cost sv (checkAt q (r.contact sd (reflectSlope q) none).ret (f.contact sd q none).ret)
    V (fv _)
  simp only [queryInterval,Index.verify,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure,Nat.add_zero]
  omega

end DCH.IntervalTree
