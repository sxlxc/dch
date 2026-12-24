module

public import DCH.Hull.ChartBucketRisePatchCompute
import Mathlib.Tactic

/-! Rewrite the existing arithmetic route, extreme pointers, and historical
separator. No allocation or retirement is needed for a singleton return. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys (Page Item Key)
open Sentinels.Symbolic.RecordKeys
local notation "ρ" => BTree.Addressed.DirectoryMachine.row
open Merger.Physical.BridgeCode (Script Atom ops assign)
open PageEditMachine (Kept Ref keyRow descRow)
open QueryPageMachine (separator endpoint midpoint)
open PageKeyMachine (KeyAt CutAt)
open scoped Classical

variable {α : Type} {addr slot : α→ℕ} {fb : Row} {tag : Point→ℕ}
    {l r : Page α} {h k : Rows 4} {i j d n hd left right a b x y z u v w : ℕ}


abbrev Mem := PointerMachine.Store 32 4
abbrev Code := Script 32 4


def forkRow (n d x y : ℕ) := PageSeekMachine.nodeRow (.ptr n) d (.ptr x) (.ptr y)
def sepRow (a b : ℕ) := ρ (.scalar 1) (.ptr a) (.ptr b) .nil
def route (l r : Page α) (i j : ℕ) := ρ (.scalar (separator l.high r.low).num)
  (.scalar (separator l.high r.low).den) (.ptr i) (.ptr j)

structure Site (h : Rows 4) (n d x y i j : ℕ) : Prop where
  nav : h.lookup n=some (forkRow x d i j)
  desc : ∃u v,h.lookup d=some (descRow u v y)
  cut : ∃u v,h.lookup x=some (sepRow u v)
  numeric : ∃t,h.lookup y=some t
  distinct : d≠x ∧ d≠y ∧ x≠y
  separate : n≠d ∧ n≠x ∧ n≠y

def put : Code := ops [.read 16 1 10,.read 16 0 11,.read 10 2 12,
  .write 12 0 8,.write 12 1 9,.write 12 2 4,.write 12 3 5,
  .write 10 0 2,.write 10 1 3,.write 11 1 17,.write 11 2 18]
def result (h : Rows 4) (l r : Page α) (d x y lo hi lv rv p q : ℕ) : Rows 4 :=
  ((h.insert y (route l r lv rv)).insert d (descRow lo hi y)).insert x (sepRow p q)

theorem put_exec (s : Mem) (old : Site s.heap n d x y i j) (l r : Page α)
    {lo hi lv rv p q : ℕ}
    (start : s.reg 16=.ptr n) (lower : s.reg 17=.ptr p) (upper : s.reg 18=.ptr q)
    (lo_ : s.reg 2=.ptr lo) (hi_ : s.reg 3=.ptr hi)
    (lv_ : s.reg 4=.ptr lv) (rv_ : s.reg 5=.ptr rv)
    (num : s.reg 8=.scalar (separator l.high r.low).num)
    (den : s.reg 9=.scalar (separator l.high r.low).den) :
    ∃t,put.exec s=some t ∧ t.heap=result s.heap l r d x y lo hi lv rv p q ∧
      ∀i : Fin 32, 16 ≤ i.val → t.reg i=s.reg i := by
  obtain ⟨u,v,desc⟩ := old.desc
  obtain ⟨w,z,sep⟩ := old.cut
  obtain ⟨previous,read⟩ := old.numeric
  have nv := old.nav
  have dx := old.distinct.1.symm
  have dy := old.distinct.2.1
  have xy := old.distinct.2.2
  let t : Mem := ⟨(((s.put 10 (.ptr d)).put 11 (.ptr x)).put 12 (.ptr y)).reg,
    result s.heap l r d x y lo hi lv rv p q⟩
  have route_ : Function.update (Function.update (Function.update (Function.update previous 0
      (.scalar (separator l.high r.low).num)) 1 (.scalar (separator l.high r.low).den))
      2 (.ptr lv)) 3 (.ptr rv) = route l r lv rv := by funext m;fin_cases m <;> rfl
  have desc_ : Function.update (Function.update (descRow u v y) 0 (.ptr lo)) 1 (.ptr hi) =
      descRow lo hi y := by funext m;fin_cases m <;> rfl
  have sep_ : Function.update (Function.update (sepRow w z) 1 (.ptr p)) 2 (.ptr q) =
      sepRow p q := by funext m;fin_cases m <;> rfl
  refine ⟨t,?_,rfl,?_⟩
  · have nv1 : (forkRow x d i j) 1=.ptr d := rfl
    have nv0 : (forkRow x d i j) 0=.ptr x := rfl
    have desc2 : (descRow u v y) 2=.ptr y := rfl
    simp [put,ops,Script.exec,Atom.exec,Store.put,start,lower,upper,lo_,hi_,lv_,rv_,num,den,nv,
      nv0,nv1,desc,desc2,sep,read,t,result,Finmap.insert_insert,
      Finmap.lookup_insert_of_ne _ dx,Finmap.lookup_insert_of_ne _ dy,Finmap.lookup_insert_of_ne _ xy,
      route_,desc_,sep_]
  · intro m big
    simp [t,Store.put,show m≠10 by omega,show m≠11 by omega,show m≠12 by omega]

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
