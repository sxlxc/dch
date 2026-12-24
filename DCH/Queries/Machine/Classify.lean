module

public import DCH.Queries.Machine.Decision
public import DCH.Queries.Samples
import Mathlib.Tactic

/-! The public tangent classification as a finite algebraic decision tree.
Its branches compute the same maximal faces and cyclic neighbors as the
geometric classifier, including endpoints and polygon vertices. -/

@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.Workspace

abbrev FaceExpr (V : ℕ) := PointExpr V × PointExpr V

def faceValue (v : Fin V → ℝ) (f : FaceExpr V) : Face := ⟨pointValue v f.1,pointValue v f.2⟩

structure ContactExpr (V : ℕ) where
  frame : Frame
  num : Scalar V
  den : Scalar V
  upper : FaceExpr V

namespace ContactExpr

def value (v : Fin V → ℝ) (c : ContactExpr V) : Candidate :=
  ⟨c.frame,c.num.eval v/c.den.eval v,faceValue v c.upper⟩

def face (c : ContactExpr V) : FaceExpr V :=
  (rotatePoint c.frame.inverse c.upper.1,rotatePoint c.frame.inverse c.upper.2)

@[simp] theorem face_value (c : ContactExpr V) (v : Fin V → ℝ) :
    faceValue v c.face=(c.value v).face := by simp [face,faceValue,Candidate.face,Frame.face,value]

def col (c : ContactExpr V) (p : PointExpr V) : Scalar V := (rotatePoint c.frame p).1

@[simp] theorem col_value (c : ContactExpr V) (p : PointExpr V) (v : Fin V → ℝ) :
    (c.col p).eval v=(c.value v).x (pointValue v p) := congrArg Prod.fst (rotate_value c.frame p v)

def lt (x y : Scalar V) := Decision.compare .less x y

@[simp] theorem lt_result (v : Fin V → ℝ) (x y : Scalar V) :
    (lt x y).eval v=decide (x.eval v<y.eval v) := by simp [lt,Relation.test]

def edge (c : ContactExpr V) (q : PointExpr V) : Decision V (Option (FaceExpr V)) := do
  let l ← lt c.upper.1.1 (c.col q)
  let r ← lt (c.col q) c.upper.2.1
  return if l && r then some c.face else none

def exterior (c : ContactExpr V) (q : PointExpr V) (d : Bool) : Decision V (Option (FaceExpr V)) := do
  let l ← lt (c.col q) c.upper.1.1
  let r ← lt c.upper.2.1 (c.col q)
  let a ← lt (c.col c.face.1) (c.col q)
  return if (l || r) && (a == d) then some c.face else none

def incident (c : ContactExpr V) (q : PointExpr V) (d : Bool) : Decision V (Option (PointExpr V)) := do
  let l ← pointEq q c.face.1
  let r ← pointEq q c.face.2
  let al ← lt (c.col c.face.1) (c.col q)
  let ar ← lt (c.col c.face.2) (c.col q)
  return if l && !r && (ar == d) then some c.face.2
    else if r && !l && (al == d) then some c.face.1 else none

@[simp] theorem face_a (c : ContactExpr V) (v : Fin V → ℝ) :
    pointValue v c.face.1=(c.value v).face.a := congrArg Face.a (face_value c v)
@[simp] theorem face_b (c : ContactExpr V) (v : Fin V → ℝ) :
    pointValue v c.face.2=(c.value v).face.b := congrArg Face.b (face_value c v)

theorem edge_result (q : PointExpr V) (v : Fin V → ℝ) (c : ContactExpr V) :
    ((c.edge q).eval v).map (faceValue v)=(c.value v).edge (pointValue v q) := by
  simp only [edge,Decision.eval_bind,lt_result,Decision.eval_pure,col_value,Candidate.edge]
  change (if _ then some c.face else none).map _ = if c.upper.1.1.eval v < _ ∧ _ < c.upper.2.1.eval v then _ else _
  split_ifs <;> simp_all

theorem exterior_result (q : PointExpr V) (d : Bool) (v : Fin V → ℝ) (c : ContactExpr V) :
    ((c.exterior q d).eval v).map (faceValue v)=(c.value v).exterior (pointValue v q) d := by
  simp only [exterior,Decision.eval_bind,lt_result,Decision.eval_pure,col_value,face_a,Candidate.exterior,Candidate.side]
  change (if _ then some c.face else none).map _ = if (_ < c.upper.1.1.eval v ∨ c.upper.2.1.eval v < _) ∧ _ then _ else _
  split_ifs <;> simp_all

theorem incident_result (q : PointExpr V) (d : Bool) (v : Fin V → ℝ) (c : ContactExpr V) :
    ((c.incident q d).eval v).map (pointValue v)=(c.value v).incident (pointValue v q) d := by
  simp only [incident,Decision.eval_bind,lt_result,Decision.eval_pure,pointEq_value,col_value,face_a,face_b,Candidate.incident,Candidate.side]
  by_cases l : pointValue v q = (c.value v).face.a <;> by_cases r : pointValue v q = (c.value v).face.b <;>
    simp [l,r]

end ContactExpr

def symbolicClassify (cs : List (ContactExpr V)) (q : PointExpr V) : Decision V (Reply V) := do
  let e ← Decision.findSome (fun c => c.edge q) cs
  let l ← Decision.findSome (fun c => c.exterior q true) cs
  let r ← Decision.findSome (fun c => c.exterior q false) cs
  let a ← Decision.findSome (fun c => c.incident q true) cs
  let b ← Decision.findSome (fun c => c.incident q false) cs
  match e,l,r,a,b with
  | some f,_,_,_,_ => return .edge f.1 f.2
  | _,some l,some r,_,_ => return .outside l.1 l.2 r.1 r.2
  | _,_,_,some p,some z =>
    if ← leftTurn q p z then return .polygon p z else return .endpoint p
  | _,_,_,_,_ => return .interior

theorem symbolicClassify_result (cs : List (ContactExpr V)) (q : PointExpr V) (v : Fin V → ℝ) :
    ((symbolicClassify cs q).eval v).value v=classify (cs.map (ContactExpr.value v)) (pointValue v q) := by
  have he := Decision.findSome_result v (fun c : ContactExpr V => c.edge q) (fun c : Candidate => c.edge (pointValue v q)) (ContactExpr.value v) (faceValue v) (ContactExpr.edge_result q v) cs
  have hl := Decision.findSome_result v (fun c : ContactExpr V => c.exterior q true) (fun c : Candidate => c.exterior (pointValue v q) true) (ContactExpr.value v) (faceValue v) (ContactExpr.exterior_result q true v) cs
  have hr := Decision.findSome_result v (fun c : ContactExpr V => c.exterior q false) (fun c : Candidate => c.exterior (pointValue v q) false) (ContactExpr.value v) (faceValue v) (ContactExpr.exterior_result q false v) cs
  have ha := Decision.findSome_result v (fun c : ContactExpr V => c.incident q true) (fun c : Candidate => c.incident (pointValue v q) true) (ContactExpr.value v) (pointValue v) (ContactExpr.incident_result q true v) cs
  have hb := Decision.findSome_result v (fun c : ContactExpr V => c.incident q false) (fun c : Candidate => c.incident (pointValue v q) false) (ContactExpr.value v) (pointValue v) (ContactExpr.incident_result q false v) cs
  simp only [symbolicClassify,Decision.eval_bind,classify,outsidePair,vertexPair,←he,←hl,←hr,←ha,←hb]
  cases (Decision.findSome (fun c : ContactExpr V => c.edge q) cs).eval v <;>
    cases (Decision.findSome (fun c : ContactExpr V => c.exterior q true) cs).eval v <;>
    cases (Decision.findSome (fun c : ContactExpr V => c.exterior q false) cs).eval v <;>
    cases (Decision.findSome (fun c : ContactExpr V => c.incident q true) cs).eval v <;>
    cases (Decision.findSome (fun c : ContactExpr V => c.incident q false) cs).eval v <;>
    simp [Reply.value,faceValue,vertex]
  all_goals split_ifs <;> rfl

end DCH.Primal.Physical.Workspace
