module

public import DCH.Parametric.TicketCalls
import Mathlib.Tactic

/-! Instrument a merger with a field on each caller base for the
immutable line reference. Its public machine entry points accept
already tagged streams. The geometric merger contract applies to the
erased operations, and every returned locator yields its original row. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Ticket
open Merger Cslib.Algorithms.Lean
open scoped Classical

structure Store (P : Program) where
  core : P.machine.State
  fields : Fields
  packet : Option (List Named)

def output {P : Program} (o : Output P) (inputs : ℕ) : CallResult (Store P) :=
  ⟨⟨o.core.state,o.fields,o.reported⟩,o.core.output,o.work,2*o.core.peak+4*(inputs+o.core.output.length)+4⟩

def newCall (P : Program) (a b : List Named) (r : CallResult (Store P)) :=
  ∃ z,P.operations.create (a.map Prod.fst) (b.map Prod.fst) z ∧ r=output (create (P:=P) a b z) (a.length+b.length)

def replaceCall (P : Program) (s : Store P) (d : Bool) (i : ℕ) (xs : List Named) (r : CallResult (Store P)) :=
  ∃ z,P.operations.replace s.core d i (xs.map Prod.fst) z ∧ r=output (replace (P:=P) s.core s.fields xs z) xs.length

def operations (P : Program) (id : Point→ℕ) : Operations (Store P) where
  create l r := newCall P (named id l) (named id r)
  replace s d i xs := replaceCall P s d i (named id xs)
  space s := 2*P.operations.space s.core+4*(s.packet.getD []).length+2
  read s := P.read s.core

def Represents {P : Program} (rep : P.machine.State→Inputs→LocatorTable→Bases→Prop)
    (id : Point→ℕ) (s : Store P) (I : Inputs) (loc : LocatorTable) :=
  I.Legal ∧ (∃ base,rep s.core I loc base ∧ Holds s.fields id I base) ∧
    (s.packet.getD []).length≤I.left.length+I.right.length

theorem splice_len (p : Point) (l xs : List Point) : (Merger.splice p l xs).length≤xs.length+l.length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    simp only [Merger.splice,List.length_cons]
    split <;> simp only [List.length_append,List.length_cons] <;> omega

theorem replace_len (I : Inputs) (d : Bool) (p : Point) (xs : List Point) :
    (I.replace d p xs).left.length+(I.replace d p xs).right.length≤I.left.length+I.right.length+xs.length := by
  cases d <;> simp [Inputs.replace,Inputs.write,Inputs.side] <;> linarith only [splice_len p xs I.left,splice_len p xs I.right]

theorem report_len (I J : Inputs) : (I.report J).length≤J.left.length+J.right.length :=
  (List.length_filter_le ..).trans (visible_len J)

variable {P : Program} {rep : P.machine.State→Inputs→LocatorTable→Bases→Prop} {φ : P.machine.State→ℕ} {C : ℕ}
variable (hs : BaseIdentity P rep φ C) (id : Point→ℕ)
include hs

theorem new_fields (I : Inputs) (hi : I.Legal) (z : CallResult P.machine.State) (run : P.operations.create I.left I.right z) :
    let ans := output (create (P:=P) (named id I.left) (named id I.right) z) (I.left.length+I.right.length)
    ∃ loc, Represents rep id ans.state I loc ∧ ans.output=I.visible.map loc.locate ∧ ans.state.packet=some (named id I.visible) ∧
      ans.time+φ ans.state.core≤(2*C+45)*(1+I.left.length+I.right.length) ∧
      ans.peak≤(2*C+45)*(1+I.left.length+I.right.length) := by
  let a := P.marshal P.blank I.left
  let b := P.marshal a.state I.right
  obtain ⟨loc,bs,holds,left,right,outs,pay,peak⟩ := (hs.create I hi (fun _ => none) (by simp)).2 z run
  let fields := write (fun _ => none) (wire a.bases (named id I.left)++wire b.bases (named id I.right))
  have tags : Holds fields id I bs := init_fields hs holds id a.bases b.bases (P.marshal_points ..) (P.marshal_points ..) left right
  obtain ⟨seen,tm⟩ := read_output hs holds fields id tags I.visible (fun p m => m)
  let ans := output (create (P:=P) (named id I.left) (named id I.right) z) (I.left.length+I.right.length)
  have equal : ans.state.packet=some (named id I.visible) := by simpa [ans,output,create,named_points,outs,fields,a,b] using seen
  have arity : z.output.length=I.visible.length := outs ▸ List.length_map ..
  have bounds := visible_len I
  refine ⟨loc,⟨hi,⟨bs,holds,?_⟩,?_⟩,outs,equal,?_,?_⟩
  · simpa [ans,output,create,named_points,fields,a,b] using tags
  · change (ans.state.packet.getD []).length≤_;rw [equal];simpa [named_len] using bounds
  · simp only [output,create,named_points,named_len]
    rw [outs]
    change z.time+(readMany z.state fields _).time+10*(I.left.length+I.right.length)+4+φ z.state≤_
    rw [tm];nlinarith only [pay,bounds,Nat.zero_le (C*I.left.length),Nat.zero_le (C*I.right.length),Nat.zero_le C]
  · change 2*z.peak+4*(_+z.output.length)+4≤_
    rw [arity];nlinarith only [peak,bounds]

theorem change_fields {s : Store P} {I loc} (hr : Represents rep id s I loc) (d : Bool) (p : Point) (xs : List Point)
    (hl : LegalReplace I d p xs) (z : CallResult P.machine.State) (run : P.operations.replace s.core d (loc.locate p) xs z) :
    let new_ := I.replace d p xs
    let ans := output (replace (P:=P) s.core s.fields (named id xs) z) xs.length
    ∃ next, Represents rep id ans.state new_ next ∧ ans.output=(I.report new_).map next.locate ∧
      ans.state.packet=some (named id (I.report new_)) ∧ (∀ q∈I.visible,q∈new_.visible → next.locate q=loc.locate q) ∧
      ans.time+φ ans.state.core≤φ s.core+(2*C+45)*(1+xs.length+ans.output.length) ∧
      ans.peak≤(2*C+45)*(1+I.left.length+I.right.length+xs.length) := by
  obtain ⟨legal,⟨bs,hold,old⟩,_⟩ := hr
  let J := I.replace d p xs
  let pack := P.marshal s.core xs
  obtain ⟨next,bs',ok,moved,stable,_,outs,pay,peak⟩ := (hs.replace _ _ _ _ hold d p xs hl (fun _ => none) (by simp)).2 z run
  let fields := (install s.fields pack.bases (named id xs)).ret
  have tags : Holds fields id J bs' := next_fields hs legal hl ok id s.fields old _ (P.marshal_points ..) moved
  obtain ⟨seen,tm⟩ := read_output hs ok fields id tags (I.report J) (fun _ m => (List.mem_filter.mp m).1)
  let ans := output (replace (P:=P) s.core s.fields (named id xs) z) xs.length
  have equal : ans.state.packet=some (named id (I.report J)) := by simpa [ans,output,replace,named_points,outs,fields,pack,J] using seen
  have arity : z.output.length=(I.report J).length := outs ▸ List.length_map ..
  have n := report_len I J
  refine ⟨next,⟨hl.result,⟨bs',ok,?_⟩,?_⟩,outs,equal,stable,?_,?_⟩
  · simpa [ans,output,replace,named_points,fields,pack] using tags
  · change (ans.state.packet.getD []).length≤_;rw [equal];simpa [named_len] using n
  · change ans.time+φ z.state≤φ s.core+(2*C+45)*(1+xs.length+z.output.length)
    simp only [ans,output,replace,named_points,named_len]
    change z.time+(readMany z.state fields _).time+(4*(named id xs).length+1)+5*xs.length+3+φ z.state≤_
    rw [outs,tm,named_len,List.length_map];change z.time+(6*(I.report J).length+1)+(4*xs.length+1)+5*xs.length+3+φ z.state≤φ s.core+(2*C+45)*(1+xs.length+(I.report J).length)
    rw [←arity]
    nlinarith only [pay,Nat.zero_le (C*xs.length),Nat.zero_le (C*z.output.length),Nat.zero_le C]
  · change 2*z.peak+4*(xs.length+z.output.length)+4≤_
    have enough := n.trans (replace_len I d p xs)
    rw [arity];nlinarith only [peak,enough]

theorem spec : Spec (operations P id) (Represents rep id) (fun s => φ s.core) (2*C+45) := by
  constructor
  · rintro s I loc ⟨_,⟨base,ok,_⟩,_⟩
    exact hs.coordinateSpec.locators _ _ _ ⟨_,ok⟩
  · rintro s I loc ⟨_,⟨bs,ok,_⟩,size⟩
    have bound := hs.live _ _ _ _ ok
    change 2*s.core.heap.keys.card+4*(s.packet.getD []).length+2 ≤ _
    nlinarith only [bound,size]
  · intro I hi
    obtain ⟨z,run⟩ := hs.coordinateSpec.create_total I hi
    exact ⟨_,z,by simpa [named_points] using run,rfl⟩
  · rintro I hi _ ⟨z,run,rfl⟩
    have op : P.operations.create I.left I.right z := by simpa only [named_points] using run
    obtain ⟨loc,valid,outs,_,clock,peak⟩ := new_fields hs id I hi z op
    simpa only [named_len] using (show ∃ _,_ from ⟨loc,valid,outs,clock,peak⟩)
  · rintro s I loc ⟨_,⟨bs,ok,_⟩,_⟩ d p xs hl
    obtain ⟨z,run⟩ := hs.coordinateSpec.replace_total _ _ _ ⟨bs,ok⟩ d p xs hl
    exact ⟨_,z,by simpa only [named_points] using run,rfl⟩
  · rintro s I loc valid d p xs hl _ ⟨z,run,rfl⟩
    have op : P.operations.replace s.core d (loc.locate p) xs z := by simpa only [named_points] using run
    obtain ⟨loc',valid',outs,_,stable,clock,peak⟩ := change_fields hs id valid d p xs hl z op
    simpa only [named_len] using (show ∃ _,_ from ⟨loc',valid',outs,stable,clock,peak⟩)

end DCH.Parametric.Ticket
