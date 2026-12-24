module

public import DCH.Merger.EventWork
import Mathlib.Tactic

/-! The overall scan budget for an ordinary recursive site. Outer vertices
in disjoint selected extents and scanned inversions are charged once. Inner
vertices are charged only in a newly established inverted interval or at a
newly selected pivot. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay
open scoped Classical

variable {S T U : Finset Point} {H : Finset Shortcut}
local notation "End" => SiteEnd S T H
local notation "Event" => PhaseEvent S T H
local notation "A" => UpperChain S
local notation "D" => UpperChain U

namespace Overlay

def sharpWindow (L : List Point) (sort : L.Pairwise fun a b => a.1 < b.1) (lo hi : ℝ) : Window (edges L) lo hi :=
  if ord : lo ≤ hi then ((ColumnArray.build L sort).range sort lo hi ord (ColumnArray.valid_build sort lo) (ColumnArray.valid_build sort hi)).view
  else ⟨[],edges L,[],by simp,by simp,by simp⟩

def sharpWindows (S U : Finset Point) : EdgeWindows S U := fun l r =>
  (sharpWindow (UpperChain S) (upperChain_increasing S) l r,sharpWindow (UpperChain U) (upperChain_increasing U) l r)

theorem sharpWindows_tight : TightWindows (sharpWindows S U) := by
  intro l r ord
  simp only [sharpWindows,sharpWindow,ord,↓reduceDIte]
  exact ⟨fun _ he => Range.tight _ he,fun _ he => Range.tight _ he⟩

end Overlay
namespace PhaseEvent

def reversed : Event → Bool | .inverted .. => true | .selected .. => false

def sweeps (event : Event) (z : Point) := z.1 ∈ Ioo event.low event.high

def outsideRecord (events : List Event) (z : Point) := ∃ e ∈ events, e.reversed = true ∧ e.sweeps z

def countSwept (events : List Event) (points : List Point) (onlyReversed : Bool) :=
  points.countP (fun z => decide (∃ e ∈ events, (onlyReversed = true → e.reversed = true) ∧ e.sweeps z))

private theorem count_split (L : List Point) (h k : Point → Prop) (disjoint : ∀ z, h z → ¬k z) :
    L.countP (fun z => decide (h z ∨ k z)) = L.countP (fun z => decide (h z)) + L.countP (fun z => decide (k z)) := by
  induction L with
  | nil => rfl
  | cons z L ih =>
    rw [List.countP_cons,List.countP_cons,List.countP_cons,ih]
    by_cases a : h z
    · simp [a,disjoint z a]; omega
    · simp [a]; omega

theorem sum_swept (events : List Event) (points : List Point) (only : Bool) (ordered : events.Pairwise fun e f => e.high ≤ f.low) :
    (events.map (fun e => if only then e.innerCharge points else openColumns points e.low e.high)).sum = countSwept events points only := by
  induction events with
  | nil => simp [countSwept]
  | cons e F ih =>
    obtain ⟨sep,tail⟩ := List.pairwise_cons.mp ordered
    let pass (e : Event) := only = true → e.reversed = true
    let h (z : Point) := pass e ∧ e.sweeps z
    let k (z : Point) := ∃ f ∈ F, pass f ∧ f.sweeps z
    have apart (z : Point) (a : h z) : ¬k z := by
      rintro ⟨f,hf,_,low,_⟩; exact a.2.2.not_ge ((sep f hf).trans low.le)
    have union (z : Point) : (∃ f ∈ e::F, pass f ∧ f.sweeps z) ↔ h z ∨ k z := by simp [h,k]
    have single : (if only then e.innerCharge points else openColumns points e.low e.high) =
        points.countP (fun z => decide (h z)) := by
      cases e <;> cases only <;> simp [innerCharge,reversed,openColumns,sweeps,low,high,h,pass]
    rw [List.map_cons,List.sum_cons,ih tail,single]
    change _ + _ = points.countP (fun z => decide (∃ f ∈ e::F, pass f ∧ f.sweeps z))
    simp only [union]
    apply Eq.trans _ ((count_split points h k apart).symm.trans ?_)
    · apply congrArg₂ Nat.add
      · apply List.countP_congr; intros; simp only [decide_eq_true_eq]
      · unfold countSwept; apply List.countP_congr; intros; simp only [decide_eq_true_eq]; rfl
    · apply List.countP_congr; intros; simp only [decide_eq_true_eq]

theorem outside_polarity {events : List Event} {W : EdgeWindows S U} {p q : End} (cert : EventList W p q events)
    {z : Point} (out : outsideRecord events z) : roof D z.1 < roof A z.1 := by
  obtain ⟨e,mem,inv,range⟩ := out
  cases e with
  | selected => simp [reversed] at inv
  | inverted => exact (cert.realized _ mem).polarity z.1 range

end PhaseEvent

theorem EventList.work_budget {W : EdgeWindows S U} (windows : TightWindows W) {p q : End}
    {events : List Event} (cert : EventList W p q events) {calls : ℕ} (callBudget : calls ≤ 2*events.length+1) :
    (events.map (PhaseEvent.work W)).sum + calls ≤ 2 * closedColumns D p.toRight.1 q.toLeft.1 +
      2 * (UpperChain S).countP (fun z => decide (PhaseEvent.outsideRecord events z)) + 16*events.length + 1 := by
  have sumBounds (L : List Event) (has : ∀ e ∈ L, e.Realized W) :
      (L.map (PhaseEvent.work W)).sum ≤ 2*(L.map (fun e => openColumns D e.low e.high)).sum +
        2*(L.map (PhaseEvent.innerCharge A)).sum + 14*L.length := by
    induction L with
    | nil => simp
    | cons e F ih =>
      have tail := ih (fun a h => has a (List.mem_cons_of_mem _ h))
      have curr := e.work_le W windows (has e (by simp))
      simp; omega
  have sum := sumBounds events cert.realized
  have charges := PhaseEvent.sum_swept events A true cert.ordered
  have outer := PhaseEvent.sum_swept events D false cert.ordered
  simp only [↓reduceIte,Bool.false_eq_true] at charges outer
  have innerEq : PhaseEvent.countSwept events A true = (UpperChain S).countP (fun z => decide (PhaseEvent.outsideRecord events z)) := by
    unfold PhaseEvent.countSwept
    apply List.countP_congr; intro v h
    simp only [decide_eq_true_eq,true_implies,PhaseEvent.outsideRecord]
    constructor
    · exact fun e => @decide_eq_true _ (Classical.propDecidable (PhaseEvent.outsideRecord events v)) e
    · exact fun e => @of_decide_eq_true _ (Classical.propDecidable (PhaseEvent.outsideRecord events v)) e
  have contained : PhaseEvent.countSwept events D false ≤ closedColumns D p.toRight.1 q.toLeft.1 := by
    apply List.countP_mono_left
    simp only [decide_eq_true_eq]
    rintro z _ ⟨e,he,_,lo,hi⟩
    exact ⟨(cert.fits e he).1.trans lo.le,hi.le.trans (cert.fits e he).2⟩
  rw [charges,outer,innerEq] at sum
  omega

theorem refinement_budget {read : ℝ → SiteInput S} {W : EdgeWindows S U} (windows : TightWindows W)
    {p q : End} {xs s bands calls} (run : PhaseRun read W p q xs s bands calls) (model : RoofSite S T U H p.point.1 q.point.1) :
    ∃ events : List Event, EventList W p q events ∧
    (events.map (PhaseEvent.work W)).sum + calls ≤ 2 * closedColumns D p.toRight.1 q.toLeft.1 +
      2 * (UpperChain S).countP (fun z => decide (PhaseEvent.outsideRecord events z)) + 16*events.length + 1 := by
  obtain ⟨events,cert,callBudget⟩ := run.charges model
  exact ⟨events,cert,cert.work_budget windows callBudget⟩

end DCH.Merger
