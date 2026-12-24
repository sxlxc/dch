module

public import DCH.Queries.Stores
public import DCH.Machine.RegisterBank
public import DCH.Machine.Assignments
import Mathlib.Tactic

/-! Finite instructions for the rotations, reflections, and homogeneous
slope arguments used by the public hull. The chart kernels and the caller
keep private data outside the nine public registers. -/

@[expose] public section
noncomputable section
namespace DCH.Primal.Physical
open PointerMachine IntervalTree

abbrev Memory (K F : ℕ) := Store (9+K) F

def port (i : Fin 9) : Fin (9+K) := Fin.castAdd K i

def Pair (m : Store 9 F) (p : Point) : Prop :=
  m.reg 1=.scalar p.1 ∧ m.reg 2=.scalar p.2

def Argument (m : Memory K F) (p : Point) : Prop := Pair m.base p

def saved (m : Memory K F) : Store K F := ⟨m.extra,m.heap⟩

@[simp] theorem saved_extend (m : Store 9 F) (e : Fin K → Word) :
    saved (m.extend e)=⟨e,m.heap⟩ := by
  simp only [saved,Store.extend,Store.mk.injEq,and_true]
  funext i
  simp [Store.extra]

/-- Four chart changes and the optional slope-reversing reflection.
Rotating requires one temporary register, and negation uses a real zero. -/
def rotate : Frame → List (Assignment 9)
  | .east => []
  | .north => [.copy 1 7,.constant 0 8,.arithmetic .sub 8 2 1,.copy 7 2]
  | .west => [.constant 0 8,.arithmetic .sub 8 1 1,.arithmetic .sub 8 2 2]
  | .south => [.copy 1 7,.copy 2 1,.constant 0 8,.arithmetic .sub 8 7 2]

def mirror (rev : Bool) : List (Assignment 9) :=
  if rev then [.constant 0 8,.arithmetic .sub 8 1 1] else []

def coords (k : Frame) (rev : Bool) := rotate k ++ mirror rev

theorem coords_eval (k : Frame) (rev : Bool) {s : Store 9 F} {p : Point} (arg : Pair s p) :
    ∃ u, Assignment.execute s (coords k rev)=some u ∧ Pair u (transform k rev p) ∧ u.reg 0=s.reg 0 := by
  obtain ⟨hx,hy⟩ := arg
  cases k <;> cases rev <;>
    simp [coords,rotate,mirror,Assignment.execute,Assignment.eval,Store.put,Pair,hx,hy,
      Function.update,Arithmetic.eval,transform,Frame.apply,reflectSlope]

def chart (k : Frame) (rev : Bool) (K F : ℕ) :=
  (Assignment.sequence 0 F (coords k rev)).bank K

theorem chart_runs (k : Frame) (rev : Bool) {s : Memory K F} {p : Point} (arg : Argument s p) :
    ∃ t, (chart k rev K F).Runs s t 12 s.size ∧ saved t=saved s ∧
      Argument t (transform k rev p) ∧ t.reg (port 0)=s.reg (port 0) := by
  obtain ⟨u,data,xy,tag⟩ := coords_eval k rev arg
  obtain ⟨walk,hp⟩ := Assignment.sequence_runs 0 _ data
  have full := (Assignment.sequence 0 F (coords k rev)).bank_runs s.extra walk
  rw [Store.extend_base] at full
  have cap : 2*(coords k rev).length ≤ 12 := by cases k <;> cases rev <;> decide
  exact ⟨_,full.mono cap le_rfl,by rw [saved_extend,hp]; rfl,
    by simpa [Argument] using xy,by simpa [Store.extend,port,Store.base] using tag⟩

/-- A homogeneous slope with positive denominator. Division by a zero
horizontal difference has Lean's totalized value zero. -/
def SlopeArg (m : Memory K F) (t : ℝ) : Prop :=
  ∃ a b : ℝ, Argument m (a,b) ∧ 0 < b ∧ a/b=t

def normSlope (F : ℕ) : Routine 9 F :=
  let zero := Assignment.sequence 0 F [.constant 0 8]
  let neg := Assignment.sequence 0 F [.arithmetic .sub 8 1 1,.arithmetic .sub 8 2 2]
  let flat := Assignment.sequence 0 F [.constant 0 1,.constant 1 2]
  Routine.seq 0 zero (Routine.branch (.less 2 8) neg
    (Routine.branch (.equal 2 8) flat (Routine.skip 9 F)))

private theorem norm_runs {s : Store 9 F} {a b : ℝ} (xy : Pair s (a,b)) :
    ∃ u v w, (normSlope F).Runs s u 10 s.size ∧ u.heap=s.heap ∧ Pair u (v,w) ∧ 0<w ∧ v/w=a/b := by
  obtain ⟨hx,hy⟩ := xy
  let z := s.put 8 (.scalar 0)
  have zero : Assignment.execute s [.constant 0 8]=some z := rfl
  have pre := (Assignment.sequence_runs 0 _ zero).1
  have nx : z.reg 1=.scalar a := by simpa [z,Store.put,Function.update] using hx
  have ny : z.reg 2=.scalar b := by simpa [z,Store.put,Function.update] using hy
  have zeroReg : z.reg 8=.scalar 0 := by simp [z,Store.put]
  rcases lt_trichotomy b 0 with neg | rfl | pos
  · let u := (z.put 1 (.scalar (-a))).put 2 (.scalar (-b))
    have data : Assignment.execute z [.arithmetic .sub 8 1 1,.arithmetic .sub 8 2 2]=some u := by
      simp [Assignment.execute,Assignment.eval,Arithmetic.eval,u,Store.put,Function.update,nx,ny,zeroReg]
    have body := (Assignment.sequence_runs 0 _ data).1
    have cmp : (Comparison.less 2 8).target z=some true := by simp [Comparison.target,ny,zeroReg,neg]
    refine ⟨u,-a,-b,?_,rfl,by simp [u,Pair,Store.put,Function.update],neg_pos.mpr neg,by simp⟩
    apply (Routine.seq_runs 0 pre (Routine.branch_runs (P:=_) (Q:=_) cmp body)).mono <;> norm_num [z,Store.put,Store.size]
  · let u := (z.put 1 (.scalar 0)).put 2 (.scalar 1)
    have data : Assignment.execute z [.constant 0 1,.constant 1 2]=some u := rfl
    have body := (Assignment.sequence_runs 0 _ data).1
    have cmp : (Comparison.less 2 8).target z=some false := by simp [Comparison.target,ny,zeroReg]
    have eq : (Comparison.equal 2 8).target z=some true := by simp [Comparison.target,ny,zeroReg]
    refine ⟨u,0,1,?_,rfl,by simp [u,Pair,Store.put,Function.update],zero_lt_one,by simp⟩
    apply (Routine.seq_runs 0 pre (Routine.branch_runs cmp (Routine.branch_runs eq body))).mono <;> norm_num [z,Store.put,Store.size]
  · have cmp : (Comparison.less 2 8).target z=some false := by simp [Comparison.target,ny,zeroReg,pos.not_gt]
    have ne : (Comparison.equal 2 8).target z=some false := by simp [Comparison.target,ny,zeroReg,pos.ne']
    refine ⟨z,a,b,?_,rfl,⟨nx,ny⟩,pos,rfl⟩
    apply (Routine.seq_runs 0 pre (Routine.branch_runs cmp (Routine.branch_runs ne (Routine.skip_runs z)))).mono <;> norm_num [z,Store.put,Store.size]

theorem normalize_runs {s : Memory K F} {a b : ℝ} (xy : Argument s (a,b)) :
    ∃ u, ((normSlope F).bank K).Runs s u 10 s.size ∧ saved u=saved s ∧ SlopeArg u (a/b) := by
  obtain ⟨u,v,w,walk,heap,xy,pos,eq⟩ := norm_runs xy
  have full := (normSlope F).bank_runs s.extra walk
  rw [Store.extend_base] at full
  exact ⟨_,full,by rw [saved_extend,heap]; rfl, v,w,by simpa [Argument] using xy,pos,eq⟩

end DCH.Primal.Physical
