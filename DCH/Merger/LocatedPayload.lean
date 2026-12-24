module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.ScanPayload
import Mathlib.Tactic

/-! Located refinement returning the two incident edge payloads at
every discovered crossing. Rank searches, cursor comparisons, record
creation and the residual slice credits are included together. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Cslib.Algorithms.Lean
open scoped Classical

variable {S T U : Finset Point} {H : Finset Shortcut} {L M : List Point} {α β : Type}
local notation "A" => UpperChain S
local notation "D" => UpperChain U
local notation "Event" => PhaseEvent S T H
local notation "W" => sharpWindows S U

variable (a : EdgeTape (UpperChain S) α) (b : EdgeTape (UpperChain U) β)

/-- One list case per invocation and one output cell per event. -/
def inspectLog : List Event → List (EventViews A) → List (EventViews D) → TimeM ℕ (List (ScanReply α β))
  | e::es,i::is_,o::os => do
    TimeM.tick 2
    let x ← inspectWithEdges a b e i o
    let xs ← inspectLog es is_ os
    pure (x::xs)
  | _,_,_ => do
    TimeM.tick 1
    pure []

theorem inspectLog_exact {es : List Event} {iv : List (EventViews A)} {ov : List (EventViews D)}
    (inner : List.Forall₂ EventViews.Fits iv es) (outer : List.Forall₂ EventViews.Fits ov es)
    (ok : ∀ e ∈ es, e.Realized W) :
    let result := inspectLog a b es iv ov
    List.Forall₂ (ScanReply.Correct a b) result.ret es ∧
      result.time=(es.map (PhaseEvent.work W)).sum+14*es.length+1 := by
  induction inner generalizing ov with
  | nil => simp [inspectLog]
  | cons fit _ ih =>
    cases outer with
    | cons fits rest =>
      obtain ⟨done,paid⟩ := inspectWithEdges_exact a b _ _ _ fit fits (ok _ List.mem_cons_self)
      obtain ⟨tail,cost⟩ := ih rest (fun e h => ok e (.tail _ h))
      simp only [inspectLog,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure,TimeM.ret_pure,
        paid,cost,List.map_cons,List.sum_cons,List.length_cons]
      exact ⟨.cons done tail,by omega⟩

theorem located_payload {p q : SiteEnd S T H} {read : ℝ → SiteInput S} {xs s bands calls}
    (run : PhaseRun read W p q xs s bands calls) (model : RoofSite S T U H p.point.1 q.point.1)
    (inner : AlignedArray A p.point.1 q.point.1) (outer : AlignedArray D p.point.1 q.point.1) :
    ∃ (es : List Event) (iv : List (EventViews A)) (ov : List (EventViews D)) (ic ip oc op : ℕ),
      EventList W p q es ∧ ArraySubdivision (upperChain_increasing S) inner es iv ic ip ∧
      ArraySubdivision (upperChain_increasing U) outer es ov oc op ∧
      List.Forall₂ (ScanReply.Correct a b) (inspectLog a b es iv ov).ret es ∧
      (inspectLog a b es iv ov).time + calls+ic+oc+ip+op ≤
      inner.credit+outer.credit+2*closedColumns D p.toRight.1 q.toLeft.1+
       2*(UpperChain S).countP (fun z => decide (PhaseEvent.outsideRecord es z)) + 108*es.length+2 := by
  obtain ⟨es,iv,ov,ic,ip,oc,op,valid,si,so,vals,bound⟩ := located_refinement run model inner outer
  obtain ⟨result,paid⟩ := inspectLog_exact a b si.each so.each valid.realized
  refine ⟨es,iv,ov,ic,ip,oc,op,valid,si,so,result,?_⟩
  rw [vals,List.map_map] at bound
  change (es.map (PhaseEvent.work W)).sum+calls+ic+oc+ip+op ≤ _ at bound
  omega

end DCH.Merger
