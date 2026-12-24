module

public import DCH.Hull.ChartBucketRisePatchAssemble
import Mathlib.Tactic

/-! Follow one saved left or right choice down the existing binary tree.
The search frame itself becomes the return address, so even a long
path requires no fresh record. -/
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
    {l r : Page α} {h k : Rows 4} {i j d n hd a b x y z u v w : ℕ}


variable {p q lo hi lv rv : ℕ} {s t : Mem}
variable {A B : Finset ℕ} {left_ : Bool} {ptr tail : Word}
open PairPage (mask mask_keep mask_lookup mask_keys)

variable {root : ℕ} {fs : List (Page.Frame α)} {f : Page.Frame α}
open HierarchySeekMachine (flagWord)
open Merger.Physical.BridgeCode (set)

variable {marks : List Mark} {leaf : ℕ} {R : Finset ℕ}
namespace Walk

structure State (s : Mem) (ptr acc : Word) (n lo hi : ℕ) : Prop where
  top : s.reg 24=ptr
  nil_ : s.reg 22=.nil
  prev : s.reg 21=acc
  node : s.reg 27=.ptr n
  lower : s.reg 19=.ptr lo
  upper : s.reg 20=.ptr hi

def fetch : Code := ops [.read 24 0 25,.read 24 2 26,.read 27 0 16]
def choose (left_ : Bool) : Code := ops [.write 24 0 27,.write 24 1 (if left_ then 20 else 19),
  .write 24 2 21,.write 24 3 25,.read 16 (if left_ then 1 else 2) (if left_ then 20 else 19),
  .read 27 (if left_ then 2 else 3) 27,.assignment (.copy 24 21),.assignment (.copy 26 24)]
def advance : Code := .seq fetch (.branch (.equal 25 22) (choose true) (choose false))

variable {acc : Word}

theorem advance_exec (s : Mem)
    (head : s.heap.lookup a=some (ρ (if left_ then .nil else .scalar 1) (.ptr b) tail .nil))
    (nav : s.heap.lookup n=some (forkRow x d i j)) (cut : s.heap.lookup x=some (sepRow p q))
    (vn : a≠n) (vx : a≠x) (old : State s (.ptr a) acc n lo hi) :
    ∃t,advance.exec s=some t ∧ State t tail (.ptr a) (child left_ i j) (child left_ lo q) (child left_ p hi) ∧
      t.heap.lookup a=some (cell left_ n (child left_ hi lo) acc) ∧
      Effect s.heap t.heap {a} ∧ ∀m : Fin 32,28 ≤ m.val → t.reg m=s.reg m := by
  let w := if left_ then Word.nil else Word.scalar 1
  let r := ρ w (.ptr b) tail .nil
  let next := cell left_ n (child left_ hi lo) acc
  let u := ((s.put 25 w).put 26 tail).put 16 (.ptr x)
  have init : fetch.exec s=some u := by
    simp [fetch,ops,Script.exec,Atom.exec,old.top,old.node,head,nav,Store.put,u,w,
      forkRow,PageSeekMachine.nodeRow,BTree.Addressed.DirectoryMachine.row]
  let z := if left_ then u.put 20 (.ptr p) else u.put 19 (.ptr q)
  let v := ((z.put 27 (.ptr (child left_ i j))).put 21 (.ptr a)).put 24 tail
  let t : Mem := ⟨v.reg,s.heap.insert a next⟩
  have change : Function.update (Function.update (Function.update (Function.update
      r 0 (.ptr n)) 1 (.ptr (child left_ hi lo))) 2 acc) 3 w=next := by
    funext k;fin_cases k <;> rfl
  have live := Finmap.mem_of_lookup_eq_some head
  have shape : t.heap.keys=s.heap.keys := by
    ext k
    simp only [t,Finmap.mem_keys,Finmap.mem_insert]
    grind
  have rd : s.heap.lookup a=some r := head
  refine ⟨t,?_,?_,Finmap.lookup_insert _,⟨shape,fun _ hi => Finmap.lookup_insert_of_ne _ (by simpa using hi)⟩,?_⟩
  · have ix := vx.symm
    have in_ := vn.symm
    have nv2 : forkRow x d i j 2=.ptr i := rfl
    have nv3 : forkRow x d i j 3=.ptr j := rfl
    have sp1 : sepRow p q 1=.ptr p := rfl
    have sp2 : sepRow p q 2=.ptr q := rfl
    cases left_ <;>
      simp [advance,init,choose,ops,Script.exec,Atom.exec,Assignment.eval,Comparison.target,w,Store.put,
        old.nil_,old.top,old.node,old.lower,old.upper,old.prev,t,v,z,u,rd,child,nav,cut,
        Finmap.insert_insert,Finmap.lookup_insert_of_ne _ ix,Finmap.lookup_insert_of_ne _ in_,nv2,nv3,sp1,sp2]
    all_goals
      simp only [w,child,Bool.false_eq_true,ite_false,ite_true] at change
      rw [change]
  · cases left_
    · exact ⟨rfl,old.nil_,rfl,rfl,rfl,old.upper⟩
    · exact ⟨rfl,old.nil_,rfl,rfl,old.lower,rfl⟩
  · intro m big
    cases left_ <;>
      simp [t,v,z,u,Store.put,show m≠27 by omega,show m≠26 by omega,show m≠25 by omega,show m≠24 by omega,
        show m≠21 by omega,show m≠20 by omega,show m≠19 by omega,show m≠16 by omega]
end Walk

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
