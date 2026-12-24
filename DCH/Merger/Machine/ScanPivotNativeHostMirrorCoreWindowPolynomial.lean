module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreWindowRank
import Mathlib.Tactic

/-! Polynomial formula for vertical interpolation between two homogeneous samples. Every arithmetic instruction uses only addition, multiplication or subtraction. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

open HullScan

def dx : E := minor 3 2 0 5
def px : E := prod (.var 6) dx
def py : E := .binary .add (prod (minor 3 8 6 5) (.var 1)) (prod (minor 6 2 0 8) (.var 4))
def pd : E := prod (.var 8) dx

def datum (a b : HPoint) (x d : ℝ) := coords a b ⟨x*d,0,d⟩
def atColumn (v : Fin 9 → ℝ) : HPoint := ⟨px.eval v,py.eval v,pd.eval v⟩

theorem homogeneous {a b : HPoint} {p q : Point} {x c : ℝ}
    (pa : a.At p) (pb : b.At q) (width : p.1<q.1) (scale : 0<c) :
    (atColumn (datum a b x c)).At (x,edgeHeight p q x) := by
  have gap : b.x*a.d-a.x*b.d=(q.1-p.1)*a.d*b.d := by rw [pa.2.1,pb.2.1];ring
  have order := sub_pos.mpr width
  constructor
  · change 0<c*(b.x*a.d-a.x*b.d)
    rw [gap]
    exact mul_pos scale (mul_pos (mul_pos order pa.1) pb.1)
  constructor
  · change x*c*(b.x*a.d-a.x*b.d)=x*(c*(b.x*a.d-a.x*b.d))
    rw [mul_assoc]
  change (b.x*c-x*c*b.d)*a.y+(x*c*a.d-a.x*c)*b.y=edgeHeight p q x*(c*(b.x*a.d-a.x*b.d))
  rw [gap,pa.2.1,pa.2.2,pb.2.1,pb.2.2]
  unfold edgeHeight edgeSlope
  field_simp [order.ne']
  ring

def evaluate (e : E) (dst : Reg) : Code := .seq (evalCode e) (assign (.copy 163 dst))

theorem evaluate_exec (s : Mem) (e : E) (small : e.cells≤29)
    (v : Fin 9→ℝ) (arg : Encoded s v) (dst : Reg) :
    ∃t,(evaluate e dst).exec s=some t ∧ t.heap=s.heap ∧ t.reg dst=.scalar (e.eval v) ∧
      ∀i : Reg,i.val<163 → i≠dst → t.reg i=s.reg i := by
  obtain ⟨u,run,heap,ret,kept⟩ := eval_code s e small v arg
  refine ⟨u.put dst (u.reg 163),?_,heap,(Function.update_self ..).trans ret,
    fun i low ne => (Function.update_of_ne ne ..).trans (kept _ low)⟩
  simp only [evaluate,Script.exec,run,Option.bind_some]
  rfl

def interpolate : Code := .seq (evaluate px 159) (.seq (evaluate py 160) (evaluate pd 161))

structure Output (s : Mem) (p : Point) (i j k : Reg) where
  values : HPoint
  correct : values.At p
  x : s.reg i=.scalar values.x
  y : s.reg j=.scalar values.y
  scale : s.reg k=.scalar values.d

theorem interpolate_exec (s : Mem) (a b : HPoint) {p q : Point} {x c : ℝ}
    (pa : a.At p) (pb : b.At q) (width : p.1<q.1) (scale : 0<c)
    (arg : Encoded s (datum a b x c)) :
    ∃t,interpolate.exec s=some t ∧ t.heap=s.heap ∧
      Nonempty (Output t (x,edgeHeight p q x) 159 160 161) ∧ ∀i : Reg,i.val<159 → t.reg i=s.reg i := by
  let v := datum a b x c
  have below (i) : (operand i).val<159 := by change 150+i.val<159;omega
  obtain ⟨u,one,hu,nx,kx⟩ := evaluate_exec s px (by decide) v arg 159
  have ku (i : Reg) (lo : i.val<159) : u.reg i=s.reg i := kx _ (by omega) (fun e => lo.ne (congrArg Fin.val e))
  obtain ⟨w,two,hw,ny,ky⟩ := evaluate_exec u py (by decide) v (fun i => (ku _ (below i)).trans (arg _)) 160
  have kw (i : Reg) (lo : i.val<159) : w.reg i=s.reg i :=
    (ky _ (by omega) (by intro eq;subst i;contradiction)).trans (ku _ lo)
  obtain ⟨t,three,ht,nd,kd⟩ := evaluate_exec w pd (by decide) v (fun i => (kw _ (below i)).trans (arg _)) 161
  refine ⟨t,?_,ht.trans (hw.trans hu),⟨⟨atColumn v,homogeneous pa pb width scale,
    (kd _ (by decide) (by decide)).trans ((ky _ (by decide) (by decide)).trans nx),
    (kd _ (by decide) (by decide)).trans ny,nd⟩⟩,?_⟩
  · simp only [interpolate,Script.exec,one,two,three,Option.bind_some]
  exact fun i lo => (kd i (by omega) (by intro eq;subst i;contradiction)).trans (kw _ lo)

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
