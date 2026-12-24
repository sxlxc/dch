module

public import DCH.Hull.ChartBucketLeafRoute
import Mathlib.Tactic

/-! Derive a query endpoint from the historical comparison records. The
crossing is stored as a homogeneous pair. No division, perturbation
evaluation or externally supplied numerical separator is required. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.LeafPage.Numeric
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys (Key)
open Sentinels.Symbolic.RecordKeys.QueryPageMachine (endpoint)
open Sentinels.Symbolic.RecordKeys.Physical (ends)
open Sentinels.Symbolic.RecordKeys.PageKeyMachine (CutAt)
open Registry.Native (Mem)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open scoped Classical
abbrev Code := Script 14 6

def fetch : Code := ops [.read 1 1 2,.read 2 0 5,.read 2 1 3,.read 2 2 4,
  .assignment (.constant 0 6),.assignment (.constant 1 7),.assignment (.constant 2 8)]
def fixed (x : ℝ) : Code := ops [.assignment (.constant x 9),.assignment (.constant 1 10)]
def load : Code := ops [.read 3 0 9,.read 4 0 10,.read 3 1 11,.read 4 1 12,
  .assignment (.arithmetic .sub 10 9 10),.assignment (.arithmetic .sub 12 11 9)]
def norm : Code := .branch (.less 9 6) (assign (.arithmetic .sub 10 9 10)) (assign (.arithmetic .add 10 9 10))
def code : Code := .seq fetch (.branch (.equal 5 6) (fixed 0)
  (.branch (.equal 5 7) (fixed (-1)) (.branch (.equal 5 8) (fixed 1) (.seq load norm))))

theorem physical {h : Rows 6} {i z} (rd : (Arena.project (F:=4) h).lookup i=some z) :
    ∃v,h.lookup i=some v ∧ Arena.dataFields v=z := by
  rw [Arena.project_lookup] at rd
  exact Option.map_eq_some_iff.mp rd

def loaded (s : Mem) (j b d : ℕ) (x : Key) :=
  ((((((s.put 2 (.ptr j)).put 5 (.scalar (Sentinels.Symbolic.RecordKeys.Physical.Entry.tag x).val)).put
    3 (.ptr b)).put 4 (.ptr d)).put 6 (.scalar 0)).put 7 (.scalar 1)).put 8 (.scalar 2)

theorem fetch_exec (s : Mem) (x : Key) {i fb} (ptr : s.reg 1=.ptr i)
    (key : CutAt (Arena.project s.heap) fb i (.key x)) :
    ∃j b d left right,fetch.exec s=some (loaded s j b d x) ∧
      s.heap.lookup b=some left ∧ s.heap.lookup d=some right ∧
      left 0=.scalar (ends fb x).1.point.1 ∧ left 1=.scalar (ends fb x).1.point.2 ∧
      right 0=.scalar (ends fb x).2.point.1 ∧ right 1=.scalar (ends fb x).2.point.2 := by
  obtain ⟨j,t,aux,rd,⟨b,d,kr,⟨l,lr,lx,ly,_⟩,⟨r,rr,rx,ry,_⟩⟩,_⟩ := key
  obtain ⟨cut,see,cr⟩ := physical rd
  obtain ⟨payload,read,eq⟩ := physical kr
  obtain ⟨left,lb,rfl⟩ := physical lr
  obtain ⟨right,rb,rfl⟩ := physical rr
  have cp : cut 1=.ptr j := congrFun cr 1
  have tag : payload 0=.scalar (Sentinels.Symbolic.RecordKeys.Physical.Entry.tag x).val := congrFun eq 0
  have lo : payload 1=.ptr b := congrFun eq 1
  have hi : payload 2=.ptr d := congrFun eq 2
  refine ⟨j,b,d,left,right,?_,lb,rb,lx,ly,rx,ry⟩
  simp [fetch,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,ptr,see,cp,read,tag,lo,hi,loaded]

private theorem normalize (s : Mem) (dx dy : ℝ) (zero : s.reg 6=.scalar 0)
    (num : s.reg 9=.scalar dy) (den : s.reg 10=.scalar dx) :
    norm.exec s=some (s.put 10 (.scalar (dx+|dy|))) := by
  by_cases neg : dy<0
  · simp [norm,Script.exec,Comparison.target,zero,num,den,neg,assign,Atom.exec,
      Assignment.eval,Arithmetic.eval,abs_of_neg neg,sub_eq_add_neg]
  · simp [norm,Script.exec,Comparison.target,zero,num,den,neg,assign,Atom.exec,
      Assignment.eval,Arithmetic.eval,abs_of_nonneg (le_of_not_gt neg)]

theorem code_exec (s : Mem) (x : Key) {i fb} (ptr : s.reg 1=.ptr i)
    (key : CutAt (Arena.project s.heap) fb i (.key x)) :
    ∃t,code.exec s=some t ∧ t.heap=s.heap ∧ t.reg 0=s.reg 0 ∧ t.reg 1=s.reg 1 ∧
      t.reg 9=.scalar (endpoint x).num ∧ t.reg 10=.scalar (endpoint x).den := by
  obtain ⟨j,b,d,l,r,fetch_,lb,rb,lx,ly,rx,ry⟩ := fetch_exec s x ptr key
  simp only [code,Script.exec,fetch_,Option.bind_some]
  cases x with
  | zero | bottom | top =>
    norm_num [Script.exec,Comparison.target,loaded,Store.put,Sentinels.Symbolic.RecordKeys.Physical.Entry.tag,
      fixed,ops,Atom.exec,Assignment.eval,endpoint,BTree.Addressed.DirectoryMachine.Ratio.scalar]
  | crossing a z h =>
    let w := loaded s j b d (.crossing a z h)
    let m := (((w.put 9 (.scalar a.point.1)).put 10 (.scalar z.point.1)).put
      11 (.scalar a.point.2)).put 12 (.scalar z.point.2)
    let dx := z.point.1-a.point.1
    let dy := z.point.2-a.point.2
    let t := (m.put 10 (.scalar dx)).put 9 (.scalar dy)
    have read : load.exec w=some t := by
      simp only [ends] at lx ly rx ry
      simp [load,ops,Script.exec,Atom.exec,w,loaded,Store.put,lb,rb,lx,ly,rx,ry,
        Assignment.eval,Arithmetic.eval,m,t,dx,dy]
    have done_ := normalize t dx dy rfl rfl rfl
    refine ⟨t.put 10 (.scalar (dx+|dy|)),?_,rfl,rfl,rfl,rfl,rfl⟩
    rw [show loaded s j b d (.crossing a z h)=w from rfl,read]
    have miss (i : Fin 14) (v : ℝ) (val : w.reg i=.scalar v) (ne : (3:ℝ)≠v) :
        (Comparison.equal 5 i).target w=some false := by
      have t : w.reg 5=.scalar 3 := by norm_num [w,loaded,Store.put,Sentinels.Symbolic.RecordKeys.Physical.Entry.tag]
      simp [Comparison.target,t,val,ne]
    simp [miss 6 0 rfl (by norm_num),miss 7 1 rfl (by norm_num),miss 8 2 rfl (by norm_num),done_]

end DCH.Primal.Physical.ChartIndex.Buckets.LeafPage.Numeric
