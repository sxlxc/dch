module

public import DCH.Merger.Machine.ClippedWingSeek
import Mathlib.Tactic

/-! The two phase-I thresholds are stored in homogeneous coordinates. Comparing by cross multiplication works for equality points as well as input vertices. The left threshold is strict. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

def denReg (right : Bool) : Reg := if right then 182 else 181

def accept (right : Bool) (x : ℝ) (p : Point) : Bool := if right then decide (p.1≤x) else decide (x<p.1)
def probe (right : Bool) : Code :=
  .branch (.equal (scanReg right) 5) (set 178 0) <| .seq (load (scanReg right) 3 177) <|
    .seq (load (scanReg right) 5 176) <| .seq (assign (.arithmetic .mul (boundReg right) 176 176)) <|
    .seq (assign (.arithmetic .mul 177 (denReg right) 177)) <|
    .branch (.less 176 177) (set 178 (if right then 0 else 1)) (set 178 (if right then 1 else 0))

def flag (right : Bool) (x : ℝ) (zs : List Point) : Word :=
  .scalar (if zs.head?.any (accept right x) then 1 else 0)

theorem probe_exec (s : Mem) (right : Bool) (loc : Point→ℕ) (x : ℝ) (zs : List Point)
    (cols : ∀p∈zs,Column s.heap (loc p) p)
    (at_ : s.reg (scanReg right)=wingEnd loc zs) {a : ℝ} (hp : 0<a)
    (col : s.reg (boundReg right)=.scalar (x*a)) (den : s.reg (denReg right)=.scalar a) (null : s.reg 5=.nil) :
    ∃t,(probe right).exec s=some t ∧ t.heap=s.heap ∧ t.reg 178=flag right x zs ∧
      ∀i : Reg,i≠176 → i≠177 → i≠178 → t.reg i=s.reg i := by
  cases zs with
  | nil =>
    refine ⟨s.put 178 (.scalar 0),?_,rfl,rfl,fun i _ _ h => Function.update_of_ne h ..⟩
    simp [probe,Script.exec,Comparison.target,at_,wingEnd,name,null,BridgeCode.set,assign,Atom.exec,Assignment.eval]
  | cons p ps =>
    obtain ⟨scale,pos,num,base⟩ := cols p List.mem_cons_self
    let b := s.put 177 (.scalar (p.1*scale))
    let c := b.put 176 (.scalar scale)
    let u := c.put 176 (.scalar (x*a*scale))
    let v := u.put 177 (.scalar (p.1*scale*a))
    let t := v.put 178 (flag right x (p::ps))
    have ptr : s.reg (scanReg right)=.ptr (loc p) := at_
    have rd : (load (scanReg right) 3 177 : Code).exec s=some b := read_exec ptr num
    have pb : b.reg (scanReg right)=.ptr (loc p) := by cases right <;> simpa [b,Store.put,scanReg,Function.update] using ptr
    have ds : (load (scanReg right) 5 176 : Code).exec b=some c := read_exec pb base
    have sc : (assign (.arithmetic .mul (boundReg right) 176 176) : Code).exec c=some u := by
      cases right <;> simp [boundReg] at col <;>
        simp [u,b,c,boundReg,assign,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,Store.put,Function.update,col]
    have st : (assign (.arithmetic .mul 177 (denReg right) 177) : Code).exec u=some v := by
      cases right <;> simp [denReg] at den <;>
        simp [v,u,b,c,denReg,assign,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,Store.put,Function.update,den]
    have ne : (Comparison.equal (scanReg right) 5).target s=some false := by simp [Comparison.target,ptr,null]
    have check : (Comparison.less 176 177).target v=some (decide (x<p.1)) := by
      simp [Comparison.target,v,u,Store.put,Function.update,mul_right_comm p.1 scale a,
        mul_lt_mul_iff_left₀ pos,mul_lt_mul_iff_left₀ hp]
    have data : flag right x (p::ps)=.scalar (if accept right x p then 1 else 0) := rfl
    refine ⟨t,?_,by rfl,by simp [t,Store.put],fun i e g f => by simp [t,v,u,b,c,Store.put,e,g,f]⟩
    simp only [probe,Script.exec,ne,Option.bind_some,Bool.false_eq_true,↓reduceIte,rd,ds,sc,st,check]
    cases right <;> by_cases hit : x<p.1 <;>
      simp [hit,← not_lt,accept,BridgeCode.set,assign,Script.exec,Atom.exec,Assignment.eval,t,data]

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
