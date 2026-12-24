module

public import DCH.Merger.ArraySubdivision
import Mathlib.Tactic

/-! Execute every phase event on the subdivided arrays using its returned
edge cursors. The total includes the actual equality/ray comparisons, all
vertical rank searches, and the potential of all remaining slices. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay
open scoped Classical

variable {S T U : Finset Point} {H : Finset Shortcut}
local notation "A" => UpperChain S
local notation "D" => UpperChain U
local notation "Event" => PhaseEvent S T H
local notation "W" => sharpWindows S U

structure EventAnswer where
  left : Option Point
  right : Option Point
  comparisons : ℕ

def inspectViews (e : Event) (a : EventViews A) (d : EventViews D) : EventAnswer :=
  match e with
  | .selected _ _ v _ =>
    let l := shootArray (v.probe false) (d.left.cursor true)
    let r := shootArray (v.probe true) (d.right.cursor false)
    ⟨l.point,r.point,l.tests+r.tests⟩
  | .inverted _ _ _ _ _ =>
    let l := scanArrays true d.lo d.x (a.left.cursor true) (d.left.cursor true)
    let r := scanArrays false d.x d.hi (a.right.cursor false) (d.right.cursor false)
    ⟨l.hit,r.hit,l.visits+r.visits⟩

def PhaseEvent.answers : Event → Option Point × Option Point
  | .selected _ _ _ c => (some c.left,some c.right)
  | .inverted _ _ _ e f => (some e.point,some f.point)

private theorem answer_eq {p p' q q' : Option Point} {t t' : ℕ} (l : p=p') (r : q=q') (c : t=t') :
    EventAnswer.mk p q t=EventAnswer.mk p' q' t' := by cases l; cases r; cases c; rfl

theorem inspectViews_correct (e : Event) (a : EventViews A) (d : EventViews D) (ha : a.Fits e) (hd : d.Fits e)
    (correct : e.Realized W) :
    inspectViews e a d = ⟨e.answers.1,e.answers.2,e.work W⟩ := by
  obtain ⟨la,xa,ra,al,ar⟩ := a
  obtain ⟨ld,xd,rd,dl,dr⟩ := d
  obtain ⟨ela,exa,era⟩ := ha
  obtain ⟨eld,exd,erd⟩ := hd
  change la=e.aColumn at ela
  change xa=e.pivot.p.1 at exa
  change ra=e.bColumn at era
  change ld=e.aColumn at eld
  change xd=e.pivot.p.1 at exd
  change rd=e.bColumn at erd
  subst la xa ra ld xd rd
  have aa := al.cursor_items (upperChain_increasing S) true
  have ab := ar.cursor_items (upperChain_increasing S) false
  have da := dl.cursor_items (upperChain_increasing U) true
  have db := dr.cursor_items (upperChain_increasing U) false
  cases e with
  | selected lo hi v c =>
    have hl := shootArray_exact (v.probe false) (dl.cursor true)
    have hr := shootArray_exact (v.probe true) (dr.cursor false)
    rw [da] at hl
    rw [db] at hr
    simp only [↓reduceIte,Bool.false_eq_true] at hl hr
    have p := correct.2.1
    have q := correct.2.2.1
    change (shoot (v.probe false) (sharpWindow D (upperChain_increasing U) lo v.p.1).middle.reverse).point = _ at p
    change (shoot (v.probe true) (sharpWindow D (upperChain_increasing U) v.p.1 hi).middle).point = _ at q
    exact answer_eq ((congrArg Shot.point hl).trans p) ((congrArg Shot.point hr).trans q)
      (congrArg₂ Nat.add (congrArg Shot.tests hl) (congrArg Shot.tests hr))
  | inverted lo hi v e f =>
    have hl := scanArrays_backward lo v.p.1 (al.cursor true) (dl.cursor true)
    have hr := scanArrays_forward v.p.1 hi (ar.cursor false) (dr.cursor false)
    rw [aa,da] at hl; rw [ab,db] at hr
    have lval := congrArg ScanResult.hit hl
    have rval := congrArg ScanResult.hit hr
    have lt := congrArg ScanResult.visits hl
    have rt := congrArg ScanResult.visits hr
    have l := correct.leftScan
    have r := correct.rightScan
    simp only [sharpWindows] at l r
    have L : (scanArrays true lo v.p.1 (al.cursor true) (dl.cursor true)).hit = some e.point := by
      apply lval.trans
      exact l
    have R : (scanArrays false v.p.1 hi (ar.cursor false) (dr.cursor false)).hit = some f.point := by
      apply rval.trans
      exact r
    apply answer_eq L R
    exact congrArg₂ Nat.add lt rt

def inspectAll : List Event → List (EventViews A) → List (EventViews D) → List EventAnswer
  | e::es,a::as,d::ds => inspectViews e a d :: inspectAll es as ds
  | _,_,_ => []

theorem inspectAll_correct {es : List Event} {a : List (EventViews A)} {d : List (EventViews D)}
    (inner : List.Forall₂ EventViews.Fits a es) (outer : List.Forall₂ EventViews.Fits d es)
    (checked : ∀ e ∈ es, e.Realized W) :
    inspectAll es a d = es.map (fun e => ⟨e.answers.1,e.answers.2,e.work W⟩) := by
  induction inner generalizing d with
  | nil => rfl
  | cons fit tail ih =>
    cases outer with
    | cons fits rest =>
      exact congrArg₂ List.cons (inspectViews_correct _ _ _ fit fits (checked _ (by simp)))
        (ih rest (fun e h => checked e (List.mem_cons_of_mem _ h)))

theorem located_refinement {p q : SiteEnd S T H} {read : ℝ → SiteInput S} {xs s bands calls}
    (run : PhaseRun read W p q xs s bands calls) (model : RoofSite S T U H p.point.1 q.point.1)
    (inner : AlignedArray A p.point.1 q.point.1) (outer : AlignedArray D p.point.1 q.point.1) :
    ∃ (events : List Event) (iv : List (EventViews A)) (ov : List (EventViews D)) (iWork iCredit oWork oCredit : ℕ),
      EventList W p q events ∧ ArraySubdivision (upperChain_increasing S) inner events iv iWork iCredit ∧
      ArraySubdivision (upperChain_increasing U) outer events ov oWork oCredit ∧
      inspectAll events iv ov = events.map (fun e => ⟨e.answers.1,e.answers.2,e.work W⟩) ∧
      ((inspectAll events iv ov).map EventAnswer.comparisons).sum + calls+iWork+oWork+iCredit+oCredit ≤
      inner.credit+outer.credit+2*closedColumns D p.toRight.1 q.toLeft.1+
       2*(UpperChain S).countP (fun z => decide (PhaseEvent.outsideRecord events z)) + 94*events.length+1 := by
  classical
  obtain ⟨events,valid,cost,plan⟩ := run.subdivision model
  obtain ⟨iv,ic,ip,ih⟩ := plan.locate (upperChain_increasing S) inner
  obtain ⟨ov,oc,op,oh⟩ := plan.locate (upperChain_increasing U) outer
  have values := inspectAll_correct ih.each oh.each valid.realized
  refine ⟨events,iv,ov,ic,ip,oc,op,valid,ih,oh,values,?_⟩
  rw [values,List.map_map]
  have bound := valid.work_budget sharpWindows_tight cost
  have a := ih.cost
  have d := oh.cost
  change (events.map (PhaseEvent.work W)).sum+calls+ic+oc+ip+op ≤ _
  omega

end DCH.Merger
