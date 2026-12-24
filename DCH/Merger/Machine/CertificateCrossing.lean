module

public import DCH.Merger.Machine.CertificateColumnsHeap

/-! Compute a finite equality column directly from its two supporting
edge pairs. Squaring the line determinant gives the same positive
denominator in both slope orientations. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.CertificateDifference
open PointerMachine FingerTree.Code SourceSplice Set
open scoped Classical

structure EdgePair where
  a : Point
  b : Point
  c : Point
  d : Point

namespace EdgePair

def dx (p q : Point) := q.1-p.1
def dy (p q : Point) := q.2-p.2
def bias (p q : Point) := p.2*dx p q-p.1*dy p q
def det (e : EdgePair) := dy e.a e.b*dx e.c e.d-dy e.c e.d*dx e.a e.b
def top (e : EdgePair) := bias e.c e.d*dx e.a e.b-bias e.a e.b*dx e.c e.d
def denom (e : EdgePair) := e.det*e.det
def num (e : EdgePair) := e.top*e.det
def Within (e : EdgePair) (x : ℝ) := x∈Ioo e.a.1 e.b.1 ∧ x∈Ioo e.c.1 e.d.1
def Meets (e : EdgePair) (x : ℝ) :=
  e.Within x ∧ edgeHeight e.a e.b x=edgeHeight e.c e.d x ∧ edgeSlope e.a e.b≠edgeSlope e.c e.d

theorem line_eq (e : EdgePair) (left : e.a.1<e.b.1) (right : e.c.1<e.d.1) (x : ℝ) :
    edgeHeight e.a e.b x=edgeHeight e.c e.d x ↔ e.top=x*e.det := by
  have p := (sub_pos.mpr left).ne'
  have q := (sub_pos.mpr right).ne'
  unfold edgeHeight edgeSlope top det bias dx dy
  field_simp
  constructor <;> intro h <;> linarith only [h]

theorem det_ne (e : EdgePair) (left : e.a.1<e.b.1) (right : e.c.1<e.d.1) :
    e.det≠0 ↔ edgeSlope e.a e.b ≠ edgeSlope e.c e.d := by
  apply not_congr
  rw [edgeSlope,edgeSlope,div_eq_div_iff (sub_pos.mpr left).ne' (sub_pos.mpr right).ne']
  exact sub_eq_zero

theorem homogeneous (e : EdgePair) {x : ℝ} (yes : e.Meets x) : 0<e.denom ∧ e.num=x*e.denom := by
  obtain ⟨⟨a,b⟩,height,slopes⟩ := yes
  have l := a.1.trans a.2
  have r := b.1.trans b.2
  exact ⟨mul_self_pos.mpr ((e.det_ne l r).mpr slopes),by rw [num,(e.line_eq l r x).mp height,denom,mul_assoc]⟩

/-- This predicate uses additions, multiplications and strict comparisons
alone. Parallel pairs, three-point coincidences, and intersections beyond
an endpoint all fail it. -/
def accepts (e : EdgePair) : Prop :=
  e.a.1*e.denom<e.num ∧ e.num<e.b.1*e.denom ∧ e.c.1*e.denom<e.num ∧ e.num<e.d.1*e.denom

theorem accepts_iff (e : EdgePair) : e.accepts ↔ ∃ x,e.Meets x := by
  constructor
  · intro ⟨a,b,c,d⟩
    have nz : e.det≠0 := fun zero => by simp [num,denom,zero] at a
    have pos : 0<e.denom := mul_self_pos.mpr nz
    let x := e.num/e.denom
    have eq : x*e.denom=e.num := div_mul_cancel₀ _ pos.ne'
    rw [←eq] at a b c d
    have spans : e.Within x := ⟨⟨(mul_lt_mul_iff_left₀ pos).mp a,(mul_lt_mul_iff_left₀ pos).mp b⟩,
      (mul_lt_mul_iff_left₀ pos).mp c,(mul_lt_mul_iff_left₀ pos).mp d⟩
    have l := spans.1.1.trans spans.1.2
    have r := spans.2.1.trans spans.2.2
    refine ⟨x,spans,(e.line_eq l r x).mpr ?_,(e.det_ne l r).mp nz⟩
    exact mul_right_cancel₀ nz (by simpa only [num,denom,←mul_assoc] using eq.symm)
  · rintro ⟨x,m⟩
    obtain ⟨pos,eq⟩ := e.homogeneous m
    simp only [accepts,eq,mul_lt_mul_iff_left₀ pos]
    exact ⟨m.1.1.1,m.1.1.2,m.1.2⟩
end EdgePair

def edx (a b : XY) : Scalar := sub b.1 a.1
def edy (a b : XY) : Scalar := sub b.2 a.2
def intercept (a b : XY) : Scalar := sub (mul a.2 (edx a b)) (mul a.1 (edy a b))
def determinant := sub (mul (edy px qx) (edx lp ln)) (mul (edy lp ln) (edx px qx))
def crossingTop := sub (mul (intercept lp ln) (edx px qx)) (mul (intercept px qx) (edx lp ln))
def crossingNum := mul crossingTop determinant
def crossingDen := mul determinant determinant

def geom (cells : Fin 6→Cell) : EdgePair := ⟨(cells 0).point,(cells 1).point,(cells 2).point,(cells 3).point⟩

def evaluation (f : Scalar) (dst : Reg) : Code :=
  .seq (assignments (f.ops valueReg tmp 0)) (assign (.copy (tmp 0) dst))

theorem evaluation_exec (f : Scalar) (small : f.cells≤128) (dst : Reg) (low : dst.val<40) {s : Mem} {v} (cert : Typed s v) :
    ∃ t,(evaluation f dst).exec s=some t ∧ t.heap=s.heap ∧ Typed t v ∧ t.reg dst=.scalar (f.eval v) ∧
      ∀ k : Reg,k.val<40 → k≠dst → t.reg k=s.reg k := by
  obtain ⟨u,run,val,held⟩ := f.execute valueReg tmp 0 v s cert
    (fun x i _ _ eq => by have h := congrArg Fin.val eq;change 40+x.val=64+i%128 at h;omega)
    (fun i j _ hi _ hj eq => by
      have h := congrArg Fin.val eq
      change 64+i%128=64+j%128 at h
      rw [Nat.zero_add] at hi hj
      simpa [Nat.mod_eq_of_lt (hi.trans_le small),Nat.mod_eq_of_lt (hj.trans_le small)] using h)
  have same (r : Reg) (h : r.val<64) : u.reg r=s.reg r := held _ (fun i _ _ eq => by
    have ht := congrArg Fin.val eq;change r.val=64+i%128 at ht;omega)
  have first := (assignments_exec ..).trans run
  let t := u.put dst (.scalar (f.eval v))
  have last : (assign (.copy (tmp 0) dst) : Code).exec u=some t := by simp [assign,Script.exec,Atom.exec,Assignment.eval,val,t]
  refine ⟨t,by simp [evaluation,Script.exec,first,last],(show u.heap=s.heap from assign_heap run),?_,by simp [t,Store.put],?_⟩
  · intro i
    have ne : valueReg i≠dst := by intro h;have := congrArg Fin.val h;change 40+i.val=dst.val at this;omega
    exact (Function.update_of_ne ne ..).trans ((same _ (by change 40+i.val<64;omega)).trans (cert i))
  · exact fun k h ne => (Function.update_of_ne ne ..).trans (same k (by omega))

def arithmetic : Code := .seq (evaluation crossingNum 30) (evaluation crossingDen 31)

theorem arithmetic_exec {s : Mem} {cells : Fin 6→Cell} (v : Typed s (sampleVal cells 0)) :
    ∃ t, arithmetic.exec s=some t ∧ t.heap=s.heap ∧ Typed t (sampleVal cells 0) ∧
      t.reg 30=.scalar (geom cells).num ∧ t.reg 31=.scalar (geom cells).denom ∧
      ∀ k : Reg, k.val<40 → k≠30 → k≠31 → t.reg k=s.reg k := by
  obtain ⟨u,first,heap,typed,num,held⟩ := evaluation_exec crossingNum (by decide) 30 (by decide) v
  obtain ⟨t,last,heap',typed',den,held'⟩ := evaluation_exec crossingDen (by decide) 31 (by decide) typed
  exact ⟨t,by simp [arithmetic,Script.exec,first,last],heap'.trans heap,typed',(held' 30 (by decide) (by decide)).trans num,den,
    fun k low a b => (held' k low b).trans (held k low a)⟩

end DCH.Merger.Physical.BridgeCode.CertificateDifference
