module

public import DCH.Merger.Machine.BridgeScript
public import DCH.Merger.ReportedBridge

/-! Division-free tests used in the native bridge search. Four
orientations classify the incident links. The two-inward case compares
the edge heights at a doubled separating abscissa using positive
horizontal spans. A missing neighbor is loaded as the candidate itself. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine

abbrev Scalar := Expr (Fin 13)
abbrev XY := Scalar × Scalar

def sub (a b : Scalar) : Scalar := .binary .sub a b
def add (a b : Scalar) : Scalar := .binary .add a b
def mul (a b : Scalar) : Scalar := .binary .mul a b
def twice (a : Scalar) : Scalar := mul (.const 2) a

def px : XY := (.var 0,.var 1)
def qx : XY := (.var 2,.var 3)
def lp : XY := (.var 4,.var 5)
def ln : XY := (.var 6,.var 7)
def rp : XY := (.var 8,.var 9)
def rn : XY := (.var 10,.var 11)
def mid : Scalar := .var 12

def cross (a b c : XY) : Scalar :=
  sub (mul (sub b.1 a.1) (sub c.2 a.2)) (mul (sub b.2 a.2) (sub c.1 a.1))

def numerator (a b : XY) : Scalar :=
  add (mul (twice a.2) (sub b.1 a.1)) (mul (sub b.2 a.2) (sub mid (twice a.1)))

def heights : Scalar :=
  sub (mul (numerator rp qx) (sub ln.1 px.1)) (mul (numerator px ln) (sub qx.1 rp.1))

def values (A B : Neighbors) (z : ℝ) (i : Fin 13) : ℝ :=
  ![A.point.1,A.point.2,B.point.1,B.point.2,(A.prev.getD A.point).1,(A.prev.getD A.point).2,
    (A.next.getD A.point).1,(A.next.getD A.point).2,(B.prev.getD B.point).1,(B.prev.getD B.point).2,
    (B.next.getD B.point).1,(B.next.getD B.point).2,2*z] i

def orient (a b c : Point) : ℝ := (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)

theorem tests (A B : Neighbors) (z : ℝ) :
    (cross px qx lp).eval (values A B z)=orient A.point B.point (A.prev.getD A.point) ∧
    (cross px qx rn).eval (values A B z)=orient A.point B.point (B.next.getD B.point) ∧
    (cross px qx ln).eval (values A B z)=orient A.point B.point (A.next.getD A.point) ∧
    (cross px qx rp).eval (values A B z)=orient A.point B.point (B.prev.getD B.point) := ⟨rfl,rfl,rfl,rfl⟩

theorem orient_ends (p q : Point) : orient p q p=0 ∧ orient p q q=0 := by unfold orient;constructor <;> ring

theorem left_incident {p q x : Point} (lr : p.1<q.1) (pre : x.1<p.1) :
    edgeSlope x p<edgeSlope p q ↔ 0<orient p q x := by
  rw [edgeSlope,edgeSlope,div_lt_div_iff₀ (sub_pos.mpr pre) (sub_pos.mpr lr)]
  unfold orient;constructor <;> intro h <;> linarith

theorem left_forward {p q x : Point} (lr : p.1<q.1) (post : p.1<x.1) :
    edgeSlope p q<edgeSlope p x ↔ 0<orient p q x := by
  rw [edgeSlope,edgeSlope,div_lt_div_iff₀ (sub_pos.mpr lr) (sub_pos.mpr post)]
  unfold orient;constructor <;> intro h <;> linarith

theorem right_incident {p q x : Point} (lr : p.1<q.1) (pre : x.1<q.1) :
    edgeSlope x q<edgeSlope p q ↔ 0<orient p q x := by
  rw [edgeSlope,edgeSlope,div_lt_div_iff₀ (sub_pos.mpr pre) (sub_pos.mpr lr)]
  unfold orient;constructor <;> intro h <;> linarith

theorem right_forward {p q x : Point} (lr : p.1<q.1) (post : q.1<x.1) :
    edgeSlope p q<edgeSlope q x ↔ 0<orient p q x := by
  rw [edgeSlope,edgeSlope,div_lt_div_iff₀ (sub_pos.mpr lr) (sub_pos.mpr post)]
  unfold orient;constructor <;> intro h <;> linarith

theorem geometry_tests {S T : Finset Point} {A B : Neighbors} (a : A.Valid S) (b : B.Valid T) (lr : A.point.1<B.point.1) (z : ℝ) :
    let f := values A B z
    let m := edgeSlope A.point B.point
    decide (0<(cross px qx lp).eval f)=A.aboveLeft m ∧ decide (0<(cross px qx rn).eval f)=B.belowRight m ∧
      decide (0<(cross px qx ln).eval f)=A.belowRight m ∧ decide (0<(cross px qx rp).eval f)=B.aboveLeft m := by
  obtain ⟨u,v,w,x⟩ := tests A B z
  dsimp only
  rw [u,v,w,x]
  refine ⟨?_,?_,?_,?_⟩
  · cases h : A.prev with
    | none => simp [Neighbors.aboveLeft,h,(orient_ends ..).1]
    | some y =>
      have ok := a.prev_ok;rw [h] at ok
      simp [Neighbors.aboveLeft,h,left_incident lr ok.2.2.1]
  · cases h : B.next with
    | none => simp [Neighbors.belowRight,h,(orient_ends ..).2]
    | some y =>
      have ok := b.next_ok;rw [h] at ok
      simp [Neighbors.belowRight,h,right_forward lr ok.2.2.1]
  · cases h : A.next with
    | none => simp [Neighbors.belowRight,h,(orient_ends ..).1]
    | some y =>
      have ok := a.next_ok;rw [h] at ok
      simp [Neighbors.belowRight,h,left_forward lr ok.2.2.1]
  · cases h : B.prev with
    | none => simp [Neighbors.aboveLeft,h,(orient_ends ..).2]
    | some y =>
      have ok := b.prev_ok;rw [h] at ok
      simp [Neighbors.aboveLeft,h,right_incident lr ok.2.2.1]

theorem height_test {S T : Finset Point} {A B : Neighbors} (a : A.Valid S) (b : B.Valid T)
    {u v : Point} (next : A.next=some u) (prev : B.prev=some v) (z : ℝ) :
    heights.eval (values A B z)≤0 ↔ edgeHeight v B.point z≤edgeHeight A.point u z := by
  have ua := a.next_ok;rw [next] at ua
  have vb := b.prev_ok;rw [prev] at vb
  have ul := sub_pos.mpr ua.2.2.1
  have vl := sub_pos.mpr vb.2.2.1
  change (2*(B.prev.getD B.point).2*(B.point.1-(B.prev.getD B.point).1)+(B.point.2-(B.prev.getD B.point).2)*(2*z-2*(B.prev.getD B.point).1))*((A.next.getD A.point).1-A.point.1)-
    (2*A.point.2*((A.next.getD A.point).1-A.point.1)+((A.next.getD A.point).2-A.point.2)*(2*z-2*A.point.1))*(B.point.1-(B.prev.getD B.point).1)≤0 ↔ _
  rw [next,prev];simp only [Option.getD_some,edgeHeight,edgeSlope]
  field_simp [ul.ne',vl.ne']
  constructor <;> intro h <;> linarith

end DCH.Merger.Physical.BridgeCode
