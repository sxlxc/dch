module

public import DCH.Merger.ReestablishTouch
import Mathlib.Tactic

/-! Costed calls to both reestablishment phases for an empty, separated,
or touching pair of horizontal domains. The side tag is retained for the
next operation. The result includes the unbounded equality if it exists. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Reestablish
open Set Overlay
open scoped Classical

def endpointCall (last first : Option Point) : List EqualityPiece × ℕ :=
  match last with
  | none => ([],1)
  | some a =>
    match first with
    | none => ([],2)
    | some b =>
      if a.1=b.1 then
        if a.2≤b.2 then ([.down a],4) else ([.down b],4)
      else ([],3)

theorem endpointCall_spec (last first : Option Point) :
    (endpointCall last first).1=endReport last first ∧ (endpointCall last first).2≤4 := by
  cases last with
  | none => exact ⟨rfl,by simp [endpointCall]⟩
  | some a =>
    cases first with
    | none => exact ⟨rfl,by simp [endpointCall]⟩
    | some b =>
      by_cases x : a.1=b.1
      · by_cases y : a.2≤b.2
        · simp [endpointCall,endReport,rayRay,x,y,Prod.ext_iff]
        · simp [endpointCall,endReport,rayRay,x,y,min_eq_right (le_of_not_ge y)]
      · simp [endpointCall,endReport,rayRay,x]

def Ordered (I : Inputs) (side : Bool) := Before (I.side side).toFinset (I.side (!side)).toFinset

theorem ordered_test {S T : Finset Point} : Before S T ↔
    match endpoint (UpperChain S) false,endpoint (UpperChain T) true with
    | some a,some b => a.1≤b.1
    | _,_ => True := by
  cases hs : endpoint (UpperChain S) false with
  | none =>
    have empty := List.getLast?_eq_none_iff.mp hs
    simp [Before,empty,Spans]
  | some a =>
    cases ht : endpoint (UpperChain T) true with
    | none =>
      have empty := List.head?_eq_none_iff.mp ht
      simp [Before,empty,Spans]
    | some b =>
      have left := (endpoint_spec _ _).mp hs
      have right := (endpoint_spec _ _).mp ht
      constructor
      · exact fun ord => ord _ _ (closure_iff_roof.mp left.1.1).1 (closure_iff_roof.mp right.1.1).1
      · intro sep x y h g
        obtain ⟨u,hu,le⟩ := h.2
        obtain ⟨v,hv,ge⟩ := g.1
        exact le.trans ((left.2 _ (upperVertices_subset _ (mem_upperChain.mp hu))).trans
          (sep.trans ((right.2 _ (upperVertices_subset _ (mem_upperChain.mp hv))).trans ge)))

theorem Ordered.replace {I : Inputs} {s d p L} (old : Ordered I s) (edit : LegalReplace I d p L) :
    Ordered (I.replace d p L) s := by
  cases d <;> cases s
  · exact old.shrink edit.shrinking Subset.rfl
  · exact old.shrink Subset.rfl edit.shrinking
  · exact old.shrink Subset.rfl edit.shrinking
  · exact old.shrink edit.shrinking Subset.rfl

/-- The root supplies the last tip of the geometrically left-hand chain
and the first tip of the right-hand chain. Each cached access costs one.
The completed public certificate therefore costs at most six operations,
independently of the input sizes and the replacement packet. -/
theorem ordered_replace {I : Inputs} {s d p L} (order : Ordered I s) (edit : LegalReplace I d p L)
    {x y : Option Point} (last : x=endpoint ((I.replace d p L).side s) false)
    (first : y=endpoint ((I.replace d p L).side (!s)) true) {visible : List Point}
    (hull : visible=(I.replace d p L).visible) :
    let run := endpointCall x y
    (StaticState.mk visible run.1 [] []).Correct (I.replace d p L) ∧ run.2+2≤6 ∧ Ordered (I.replace d p L) s := by
  let J := I.replace d p L
  have new_ := order.replace edit
  obtain ⟨eq,cost⟩ := endpointCall_spec x y
  dsimp only
  refine ⟨?_,by omega,new_⟩
  rw [eq,last,first]
  cases s with
  | false =>
    have report := Before.static (I:=J) new_ hull
    simpa only [J,Inputs.side,Bool.not_false,Bool.false_eq_true,ite_false,ite_true,←edit.result.1,←edit.result.2] using report
  | true =>
    have ready : Before J.right.toFinset J.left.toFinset := new_
    obtain ⟨r,l⟩ := ready.maximal ∅ ∅
    refine ⟨hull,?_,⟨[],by simpa using l,rfl⟩,⟨[],by simpa using r,rfl⟩⟩
    intro q
    have report := (ready.report q).trans and_comm
    simpa only [J,Inputs.side,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,←edit.result.1,←edit.result.2] using report

end DCH.Merger.Reestablish
