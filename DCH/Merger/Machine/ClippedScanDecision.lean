module

public import DCH.Merger.Machine.ClippedSampleStack
import Mathlib.Tactic

/-! The left-insertion scan on clipped vertices compares homogeneous
coordinates and a projective orientation determinant. Every comparison
uses only additions, subtractions and multiplications on the stored words. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.HullScan
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay
open scoped Classical

abbrev E := Expr (Fin 9)
def diff (a b : E) : E := .binary .sub a b
def prod (a b : E) : E := .binary .mul a b
def minor (a b c d : Fin 9) := diff (prod (.var a) (.var b)) (prod (.var c) (.var d))

def xgap : E := minor 0 5 3 2
def ygap : E := minor 1 5 4 2
def turn : E := .binary .add (diff (prod (.var 0) (minor 4 8 5 7)) (prod (.var 1) (minor 3 8 5 6)))
  (prod (.var 2) (minor 3 7 4 6))

abbrev HPoint := RayScan.Homogeneous
def coords (a b c : HPoint) : Fin 9→ℝ := ![a.x,a.y,a.d,b.x,b.y,b.d,c.x,c.y,c.d]

theorem numerical {a b c : HPoint} {p q r : Point} (hp : a.At p) (hq : b.At q) (hr : c.At r) :
    (xgap.eval (coords a b c)=0 ↔ p.1=q.1) ∧ (0<ygap.eval (coords a b c) ↔ q.2<p.2) ∧
      (turn.eval (coords a b c)<0 ↔ Scan.strictTurn p q r) := by
  have x : xgap.eval (coords a b c)=(p.1-q.1)*(a.d*b.d) := by
    change a.x*b.d-b.x*a.d=_
    rw [hp.2.1,hq.2.1];ring
  have y : ygap.eval (coords a b c)=(p.2-q.2)*(a.d*b.d) := by
    change a.y*b.d-b.y*a.d=_
    rw [hp.2.2,hq.2.2];ring
  have z : turn.eval (coords a b c)=((r.2-q.2)*(q.1-p.1)-(q.2-p.2)*(r.1-q.1))*(a.d*b.d*c.d) := by
    change a.x*(b.y*c.d-b.d*c.y)-a.y*(b.x*c.d-b.d*c.x)+a.d*(b.x*c.y-b.y*c.x)=_
    rw [hp.2.1,hp.2.2,hq.2.1,hq.2.2,hr.2.1,hr.2.2];ring
  have ab := mul_pos hp.1 hq.1
  have abc := mul_pos ab hr.1
  rw [x,y,z]
  refine ⟨by simp [ab.ne',sub_eq_zero],by simp [mul_pos_iff_of_pos_right ab,sub_pos],?_⟩
  rw [←zero_mul (a.d*b.d*c.d),mul_lt_mul_iff_left₀ abc,sub_neg]

def operand (i : Fin 9) : Reg := ⟨150+i.val,by change 150+i.val<192;omega⟩
def scratchAt (i : ℕ) : Reg := ⟨163+i%29,by change 163+i%29<192;omega⟩
def evalCode (e : E) := assignments (e.ops operand scratchAt 0)
def Encoded (s : Mem) (v : Fin 9→ℝ) := ∀i,s.reg (operand i)=.scalar (v i)

theorem eval_code (s : Mem) (e : E) (fits : e.cells≤29) (v : Fin 9→ℝ) (stored : Encoded s v) :
    ∃t,(evalCode e).exec s=some t ∧ t.heap=s.heap ∧ t.reg 163=.scalar (e.eval v) ∧
      ∀j : Reg,j.val<163 → t.reg j=s.reg j := by
  obtain ⟨t,eval_,result,keep⟩ := e.execute operand scratchAt 0 v s stored
    (fun i j _ _ eq => by have h := congrArg Fin.val eq;change 150+i.val=163+j%29 at h;omega)
    (fun i j _ ai _ aj eq => by
      have h := congrArg Fin.val eq
      change 163+i%29=163+j%29 at h
      rw [Nat.zero_add] at ai aj
      simpa [Nat.mod_eq_of_lt (ai.trans_le fits),Nat.mod_eq_of_lt (aj.trans_le fits)] using h)
  exact ⟨t,(assignments_exec ..).trans eval_,assign_heap eval_,result,fun j low => keep j (fun i _ _ eq => by
    have h := congrArg Fin.val eq;change j.val=163+i%29 at h;omega)⟩

def tag : Scan.Action→ℝ | .keep => 0 | .dropNew => -1 | .dropHead => 1

def decideTurn : Code :=
  .branch (.equal 162 5) (set 159 (tag .keep)) (.seq (evalCode turn) <|
    .branch (.less 163 19) (set 159 (tag .keep)) (set 159 (tag .dropHead)))

def decideSame : Code := .seq (evalCode ygap) <|
  .branch (.less 19 163) (set 159 (tag .dropHead)) (set 159 (tag .dropNew))

def classify : Code := .seq (evalCode xgap) (.branch (.equal 163 19) decideSame decideTurn)

private theorem set_tag (s : Mem) (a : Scan.Action) : (set 159 (tag a) : Code).exec s=some (s.put 159 (.scalar (tag a))) := rfl

/-- The third sample duplicates the current stack head when there is no
second stack element. Its pointer register still records null. -/
theorem classify_exec (s : Mem) (a b c : HPoint) (p q : Point) (tail : List (ℕ × Point))
    (pAt : a.At p) (qAt : b.At q) (rAt : c.At ((tail.map Prod.snd).head?.getD q)) (stored : Encoded s (coords a b c))
    (next : s.reg 162=sampleHead tail) (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    let ret := Scan.action p q (tail.map Prod.snd)
    ∃t,classify.exec s=some t ∧ t.heap=s.heap ∧ t.reg 159=.scalar (tag ret) ∧
      ∀i : Reg,i.val<163 → i≠159 → t.reg i=s.reg i := by
  let v := coords a b c
  obtain ⟨w,one,hw,x,keep⟩ := eval_code s xgap (by decide) v stored
  have typed : Encoded w v := fun i => (keep _ (by change 150+i.val<163;omega)).trans (stored i)
  have zw := (keep 19 (by decide)).trans zero
  obtain ⟨col,high,angle⟩ := numerical pAt qAt rAt
  by_cases eq : p.1=q.1
  · have test : (Comparison.equal 163 19).target w=some true := by simp [Comparison.target,x,zw,show xgap.eval v=0 from col.mpr eq]
    obtain ⟨u,two,hu,y,held⟩ := eval_code w ygap (by decide) v typed
    have zy := (held 19 (by decide)).trans zw
    have byY : (Comparison.less 19 163).target u=some (decide (q.2<p.2)) := by simp [Comparison.target,zy,y,v,high]
    let ret := Scan.action p q (tail.map Prod.snd)
    refine ⟨u.put 159 (.scalar (tag ret)),?_,hu.trans hw,rfl,fun i low ne => (Function.update_of_ne ne ..).trans ((held _ low).trans (keep _ low))⟩
    simp only [classify,Script.exec,one,Option.bind_some,test,↓reduceIte,decideSame,two,byY]
    by_cases h : q.2<p.2
    · simp [h,ret,Scan.action,eq,h.not_ge,set_tag]
    · simp [h,ret,Scan.action,eq,le_of_not_gt h,set_tag]
  · have test : (Comparison.equal 163 19).target w=some false := by simp [Comparison.target,x,zw,v,col,eq]
    have nw := (keep 162 (by decide)).trans next
    have nilW := (keep 5 (by decide)).trans nil_
    cases tail with
    | nil =>
      have noNext : (Comparison.equal 162 5).target w=some true := by simp [Comparison.target,nw,nilW,sampleHead,name]
      refine ⟨w.put 159 (.scalar (tag .keep)),?_,hw,by simp [Store.put,Scan.action,eq],fun i low ne => (Function.update_of_ne ne ..).trans (keep _ low)⟩
      simp only [classify,Script.exec,one,Option.bind_some,test,Bool.false_eq_true,↓reduceIte,decideTurn,noNext,set_tag]
    | cons z zs =>
      have realNext : (Comparison.equal 162 5).target w=some false := by simp [Comparison.target,nw,nilW,sampleHead,name]
      obtain ⟨u,two,hu,sign,held⟩ := eval_code w turn (by decide) v typed
      have cmp : (Comparison.less 163 19).target u=some (decide (Scan.strictTurn p q z.2)) := by
        simp [Comparison.target,sign,(held 19 (by decide)).trans zw,v,angle]
      let act := Scan.action p q ((z::zs).map Prod.snd)
      refine ⟨u.put 159 (.scalar (tag act)),?_,hu.trans hw,rfl,fun i low ne => (Function.update_of_ne ne ..).trans ((held _ low).trans (keep _ low))⟩
      simp only [classify,Script.exec,one,Option.bind_some,test,Bool.false_eq_true,↓reduceIte,decideTurn,realNext,two,cmp]
      by_cases h : Scan.strictTurn p q z.2 <;> simp [h,act,Scan.action,eq,set_tag]

end DCH.Merger.Physical.PaperReplace.ClippedLookup.HullScan
