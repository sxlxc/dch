module

public import DCH.Merger.Machine.ReplaceSymbolicSelect
public import DCH.Merger.Machine.BridgeClassifier

import Mathlib.Tactic

/-! Translate the actual expressions and branches of FindBridge. The two window endpoints supply the doubled divider, so the machine need not divide or store any auxiliary real. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts ReverseJobs
open ReversePatch
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)


namespace Direct.Symbolic
open Filter
open Specialized (Setting)
open Labelled (Manager)
variable {Y : Inputs}

namespace Online
open Perturb.Fixed
variable {s : Setting} {A : Finset Point}

open Tie (Boundary Level PairForm)
open Perturb (HasSign)
variable {N : ℕ}

open Tie (Field Kind Payload)
variable {M : ℕ}

namespace Search
open BridgeCode (Rules classifier)
abbrev Poly := MvPolynomial (Fin 8 × Bool) ℝ
abbrev Rows := Fin 8 → Payload
abbrev Points := Fin 8 → Point


def coord : Fin 13 → Poly :=
  let x := fun i => MvPolynomial.X (i,false)
  let y := fun i => MvPolynomial.X (i,true)
  ![x 0,y 0,x 1,y 1,x 2,y 2,x 3,y 3,x 4,y 4,x 5,y 5,x 6+x 7]

def polynomial : BridgeCode.Scalar → Poly
  | .const v => MvPolynomial.C v
  | .var i => coord i
  | .binary .add l r => polynomial l+polynomial r
  | .binary .sub l r => polynomial l-polynomial r
  | .binary .mul l r => polynomial l*polynomial r

def rule : Rules → Decision 8 BridgeMove
  | .out m => .done m
  | .test e y n => .branch (polynomial e) (rule y) (rule n)

def packet (a b : Neighbors) (l r : Point) : Points :=
  ![a.point,b.point,a.prev.getD a.point,a.next.getD a.point,
    b.prev.getD b.point,b.next.getD b.point,l,r]

def contents (v : Points) (i : Fin 8 × Bool) := coordinate (v i.1) i.2

variable (a b : Neighbors) (l r : Point)
local notation "pts_" => packet a b l r
local notation "mid_" => ((Prod.fst l+Prod.fst r)/2)
local notation "vals_" => BridgeCode.values a b ((Prod.fst l+Prod.fst r)/2)

theorem coordinate_value (i : Fin 13) :
    MvPolynomial.eval (contents pts_) (coord i)=vals_ i := by
  fin_cases i <;> simp [coord,contents,coordinate,packet,BridgeCode.values]
  ring

theorem polynomial_value (e : BridgeCode.Scalar) :
    MvPolynomial.eval (contents pts_) (polynomial e)=e.eval vals_ := by
  induction e with
  | const x => simp [polynomial,PointerMachine.Expr.eval]
  | var i => exact coordinate_value a b l r i
  | binary op u v hu hv =>
    cases op <;> simp only [polynomial,PointerMachine.Expr.eval,Arithmetic.eval,map_mul,map_add,map_sub,hu,hv]

theorem rule_value (q : Rules) :
    (rule q).value pts_=q.eval vals_ := by
  induction q with
  | out => rfl
  | test e y n hy hn =>
    rw [rule,Decision.value,hy,hn]
    change (if 0<MvPolynomial.eval (contents pts_) (polynomial e) then _ else _)=_
    rw [polynomial_value,Rules.eval]

theorem direction {U B : Finset Point} (va : a.Valid U) (vb : b.Valid B)
    (order : a.point.1<b.point.1) :
    (rule classifier).value pts_=Merger.direction a b mid_ :=
  (rule_value a b l r classifier).trans (BridgeCode.classifier_correct va vb order _)

end Search
end Online

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
