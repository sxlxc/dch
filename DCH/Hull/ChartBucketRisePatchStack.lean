module

public import DCH.Hull.ChartBucketRisePatchFork
import Mathlib.Tactic

/-! A return path names the actual historical fork and the far endpoint of
its unchanged sibling. The near endpoint and the descriptor identities
are read from the stored nodes when unwinding the path. -/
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


variable {p q lo hi lv rv : ℕ} {s t : Mem}

structure Ready (addr slot : α→ℕ) (fb : Row) (tag : Point→ℕ) (h : Rows 4)
    (page : Page α) (n lo hi : ℕ) : Prop where
  stored : ∃d key,PageSeekMachine.Stored addr slot fb tag h page n d key
  lower : KeyAt h fb lo page.low
  upper : KeyAt h fb hi page.high
  valid : (∀z∈page.low.origin,z.Valid tag) ∧ ∀z∈page.high.origin,z.Valid tag

theorem Ready.mono (data : Ready addr slot fb tag h l n lo hi) (keep : Kept h k) :
    Ready addr slot fb tag k l n lo hi := by
  obtain ⟨⟨d,key,stored⟩,low,high,valid⟩ := data
  exact ⟨⟨d,key,stored.mono keep⟩,keep_key low keep,keep_key high keep,valid⟩

theorem Published.ready (out : Published addr slot fb tag l r h k n d x y i j p q)
    (left : Ready addr slot fb tag (outside h d x y) l i lo p)
    (right : Ready addr slot fb tag (outside h d x y) r j q hi) :
    Ready addr slot fb tag k (Page.link l r) n lo hi := by
  have keep : Kept (outside h d x y) k := by
    intro z row rd
    rw [outside,Arena.clearedRows_lookup] at rd
    split at rd
    · contradiction
    rename_i fresh
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at fresh
    rw [out.frame _ fresh.1 fresh.2.1 fresh.2.2];exact rd
  exact ⟨⟨_,_,out.stored⟩,keep_key left.lower keep,keep_key right.upper keep,left.valid.1,right.valid.2⟩

def prepare : Code := ops [.read 21 0 16,.read 21 1 25,.read 21 3 24,.read 21 2 21,
  .read 16 2 0,.read 0 1 0,.read 16 3 1,.read 1 1 1,.read 16 0 26]
def pull : Code := .seq prepare (.branch (.equal 24 22)
  (ops [.assignment (.copy 20 17),.read 26 2 18,.assignment (.copy 25 20)])
  (ops [.read 26 1 17,.assignment (.copy 19 18),.assignment (.copy 25 19)]))

def cell (left_ : Bool) (n outer : ℕ) (tail : Word) :=
  ρ (.ptr n) (.ptr outer) tail (if left_ then .nil else .scalar 1)

def child (left_ : Bool) (p q : ℕ) := if left_ then p else q

structure Focus (h : Rows 4) (left_ : Bool) (ptr tail : Word)
    (n d x y i j lo hi p q : ℕ) : Prop where
  frame : ∃a,ptr=.ptr a ∧ h.lookup a=some (cell left_ n (child left_ hi lo) tail)
  site : Site h n d x y i j
  cut : ∃oldL oldR,h.lookup x=some (sepRow oldL oldR) ∧ if left_ then q=oldR else p=oldL

structure Input (s : Mem) (lo hi : ℕ) (ptr : Word) : Prop where
  low : s.reg 19=.ptr lo
  high : s.reg 20=.ptr hi
  cursor : s.reg 21=ptr
  nil_ : s.reg 22=.nil

theorem pull_exec {left_ : Bool} {ptr tail : Word}
    (stored : Focus s.heap left_ ptr tail n d x y i j lo hi p q)
    (lhs : ∃w,s.heap.lookup i=some w ∧ w 1=.ptr a)
    (rhs : ∃w,s.heap.lookup j=some w ∧ w 1=.ptr b)
    (input : Input s (child left_ lo q) (child left_ p hi) ptr) :
    ∃t,pull.exec s=some t ∧ t.heap=s.heap ∧ Input t lo hi tail ∧
      t.reg 0=.ptr a ∧ t.reg 1=.ptr b ∧ t.reg 16=.ptr n ∧ t.reg 17=.ptr p ∧ t.reg 18=.ptr q ∧
      ∀j : Fin 32,27 ≤ j.val → t.reg j=s.reg j := by
  obtain ⟨⟨m,rfl,frame⟩,site,x₁,x₂,read,pair⟩ := stored
  obtain ⟨u,lu,da⟩ := lhs
  obtain ⟨v,rv,db⟩ := rhs
  obtain ⟨lower,upper,head_,nil_⟩ := input
  let far := child left_ hi lo
  let w := if left_ then Word.nil else Word.scalar 1
  let base := ((((((((s.put 16 (.ptr n)).put 25 (.ptr far)).put 24 w).put 21 tail).put 0
    (.ptr i)).put 0 (.ptr a)).put 1 (.ptr j)).put 1 (.ptr b)).put 26 (.ptr x)
  have initial : prepare.exec s=some base := by
    simp [prepare,ops,Script.exec,Atom.exec,site.nav,frame,head_,lu,rv,da,db,base,
      forkRow,PageSeekMachine.nodeRow,cell,BTree.Addressed.DirectoryMachine.row,w,far,Store.put]
  cases left_ with
  | true =>
    simp only [ite_true,child] at lower upper pair
    subst x₂
    let t := ((base.put 17 (.ptr p)).put 18 (.ptr q)).put 20 (.ptr hi)
    refine ⟨t,?_,rfl,⟨lower,rfl,rfl,nil_⟩,rfl,rfl,rfl,rfl,rfl,?_⟩
    · simp [pull,Script.exec,ops,initial,Comparison.target,Atom.exec,Assignment.eval,base,w,
        Store.put,nil_,read,upper,sepRow,BTree.Addressed.DirectoryMachine.row,t,far,child]
    · intro j big
      simp [t,base,Store.put,show j≠17 by omega,show j≠18 by omega,show j≠20 by omega,
        show j≠26 by omega,show j≠16 by omega,show j≠25 by omega,show j≠24 by omega,
        show j≠21 by omega,show j≠0 by omega,show j≠1 by omega]
  | false =>
    simp only [Bool.false_eq_true,ite_false,child] at lower upper pair
    subst x₁
    let t := ((base.put 17 (.ptr p)).put 18 (.ptr q)).put 19 (.ptr lo)
    refine ⟨t,?_,rfl,⟨rfl,upper,rfl,nil_⟩,rfl,rfl,rfl,rfl,rfl,?_⟩
    · simp [pull,Script.exec,ops,initial,Comparison.target,Atom.exec,Assignment.eval,base,w,
        Store.put,nil_,read,lower,sepRow,BTree.Addressed.DirectoryMachine.row,t,far,child]
    · intro j big
      simp [t,base,Store.put,show j≠17 by omega,show j≠18 by omega,show j≠19 by omega,
        show j≠26 by omega,show j≠16 by omega,show j≠25 by omega,show j≠24 by omega,
        show j≠21 by omega,show j≠0 by omega,show j≠1 by omega]

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
