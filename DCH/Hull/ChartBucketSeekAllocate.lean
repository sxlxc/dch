module

public import DCH.Hull.ChartBucketSeekTerms
public import DCH.Hull.ChartBucketSeekSupport
public import DCH.Hull.ChartBucketFirstDirectory
import Mathlib.Tactic

/-! Allocate and register a genuinely new terminal. The leaf comparison
orders the two descriptors. The original child descriptor remains the
splice cursor even when the new key goes on the left. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys (Key Row)
open Sentinels.Symbolic (Leaf)
open BucketMemory.Native.Historical (Preserves SideAt)
open Merger.Physical.BridgeCode (Script Atom ops)
open PairPage (Child Seat)
open scoped Classical

def prepare : PairPage.Code := ops [.assignment (.copy 22 1),.assignment (.copy 2 16)]
def read : PairPage.Code := ops [.assignment (.copy 0 27),.read 0 3 3,.read 20 3 0]
def sort (left : Bool) : PairPage.Code := if left then ops [
    .assignment (.copy 3 1),.assignment (.copy 0 2)] else ops [
    .assignment (.copy 0 1),.assignment (.copy 3 2)]
def arrange : PairPage.Code := .seq read (.branch (.less 16 46) (sort true) (sort false))
def allocate : PairPage.Program := .seq 46 (prepare.code 46) (.seq 46 First.single (arrange.code 46))

def older (o : Ordering) (d e : ℕ) := if o=.lt then e else d
def newer (o : Ordering) (d e : ℕ) := if o=.lt then d else e

variable {c : Config} {q : Rows 6} {epoch : Epoch} {fb : Row}
    {m : Fleet} {i : ℕ} {x : Leaf} {o : Ordering} {y : Child} {l : ℕ}

structure Allocated (c : Config) (epoch : Epoch) (fb : Row) (q : Rows 6) (m : Fleet)
    (x : Leaf) (y : Child) (l i : ℕ) (o : Ordering) (s u : PairPage.Mem) (post : Config)
    (b : Fleet) (q' : Rows 6) : Prop where
  fresh : ∃a z,First.LeafDone c (First.reserve epoch) x q fb a z m post b q' ∧ a.heap=s.heap ∧ z.heap=u.heap
  before : Preserves s.heap u.heap
  support : Supported c.tag fb x (post.page (epoch.tree.fresh+1)) i s.heap q u.heap
  prior : Seat post u.heap fb y l
  added : ∃n,Seat post u.heap fb (epoch.tree.fresh+1,x) n
  newPage : u.reg 27=.ptr (post.page (epoch.tree.fresh+1))
  oldPage : u.reg 20=.ptr (post.page y.1)
  ordered : ∃d e v w,u.heap.lookup (post.page y.1)=some v ∧ v 3=.ptr d ∧
    u.heap.lookup (post.page (epoch.tree.fresh+1))=some w ∧ w 3=.ptr e ∧
    u.reg 0=.ptr d ∧ u.reg 1=.ptr (older o d e) ∧ u.reg 2=.ptr (newer o d e)
  saved : ∀j : Fin 47,17≤j → j≠27 → u.reg j=s.reg j

theorem arrange_runs (s : PairPage.Mem) (a b d e : ℕ) {v w}
    (old : s.reg 20=.ptr a) (new : s.reg 0=.ptr b)
    (first : s.heap.lookup a=some v) (second : s.heap.lookup b=some w)
    (arg : v 3=.ptr d) (output : w 3=.ptr e)
    (sign : s.reg 16=.scalar (Perturb.Sparse.Physical.encode o)) (zero : s.reg 46=.scalar 0) :
    ∃u,(arrange.code 46).Runs s u 14 s.size ∧ u.heap=s.heap ∧ u.reg 27=.ptr b ∧
      u.reg 0=.ptr d ∧ u.reg 1=.ptr (older o d e) ∧ u.reg 2=.ptr (newer o d e) ∧
      ∀j : Fin 47,17≤j → j≠27 → u.reg j=s.reg j := by
  let a₀ := ((s.put 27 (.ptr b)).put 3 (.ptr e)).put 0 (.ptr d)
  let u := (a₀.put 1 (.ptr (older o d e))).put 2 (.ptr (newer o d e))
  have exec : arrange.exec s=some u := by
    cases o <;>
      norm_num [arrange,read,sort,ops,Script.exec,Atom.exec,Assignment.eval,Comparison.target,
        Store.put,new,old,first,second,arg,output,sign,zero,Perturb.Sparse.Physical.encode,u,a₀,older,newer]
  refine ⟨u,(arrange.sound 46 exec).1.mono (by decide) le_rfl,rfl,?_,?_,?_,?_,?_⟩
  · simp [u,a₀,Store.put]
  · simp [u,a₀,Store.put]
  · simp [u,Store.put]
  · simp [u,Store.put]
  · intro j hi ne
    simp [u,a₀,Store.put,ne,show j≠0 by omega,show j≠1 by omega,show j≠2 by omega,show j≠3 by omega]

theorem allocate_runs (s : PairPage.Mem) (old : Archive c s.heap m epoch q fb)
    (unused : ¬c.active (epoch.tree.fresh+1)) (seat : Seat c s.heap fb y l)
    (input : SideAt fb c.tag q i (.key (Key.named c.tag x)))
    (query : s.reg 22=.ptr i) (page : s.reg 20=.ptr (c.page y.1))
    (sign : s.reg 2=.scalar (Perturb.Sparse.Physical.encode o)) (zero : s.reg 46=.scalar 0) :
    ∃u post b q',allocate.Runs s u 167 (s.size+11) ∧
      Allocated c epoch fb q m x y l i o s u post b q' := by
  let a := (s.put 1 (.ptr i)).put 16 (s.reg 2)
  have prep : prepare.exec s=some a := by
    simp [a,prepare,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,query]
  have arg : a.reg 1=.ptr i := by simp [a,Store.put]
  obtain ⟨z,post,b,q',run,made,ptr,_,_⟩ := First.single_runs a (First.reserve_ok old) unused x arg input
  obtain ⟨z',r,proof,reg,supported⟩ := supported_runs (First.lowRegs a) (First.reserve_ok old)
    unused (show (First.lowRegs a).reg 1=.ptr i from arg) input
  have lifted := LeafPage.program.bank_runs (a.extra (R:=14) (K:=33)) proof
  unfold First.lowRegs at lifted;rw [Store.extend_base] at lifted
  have same := PairPage.identical run lifted
  have heap_ : z.heap=z'.heap := by have eq := congrArg Store.heap same;exact eq
  have node : z.reg 0=z'.reg 0 := by
    have eq := congrArg (fun y => y.reg (Fin.castAdd 33 0)) same
    simp only [First.returned,Store.extend,Fin.addCases_left] at eq
    exact eq
  have id_ : post.page (epoch.tree.fresh+1)=r :=
    Word.ptr.inj ((made.root.trans made.nonempty.choose_spec.1).symm.trans (node.trans reg))
  let t := First.returned a z
  have pass (j : Fin 47) (high : 14≤j) : t.reg j=a.reg j := by
    let r : Fin 33 := ⟨j.val-14,by omega⟩
    have same : Fin.natAdd 14 r=j := by ext;simp [r];omega
    rw [←same]
    simp only [t,First.returned,Store.extend,Fin.addCases_right];rfl
  have keep (j : Fin 47) (high : 17≤j) : t.reg j=s.reg j := by
    rw [pass j (by omega)]
    simp [a,Store.put,show j≠1 by omega,show j≠16 by omega]
  have prior : Seat post t.heap fb y l := First.keep_seat made seat
  obtain ⟨n,added⟩ := First.seat made
  obtain ⟨v,d,rd,left,_⟩ := seat_read prior
  obtain ⟨w,e,rw_,right,_⟩ := seat_read added
  have low : t.reg 20=.ptr (post.page y.1) := by rw [keep _ (by decide),page,made.address _ seat.live]
  have high : t.reg 0=.ptr (post.page (epoch.tree.fresh+1)) :=
    ptr.trans (made.root.trans made.nonempty.choose_spec.1)
  have sig_ : t.reg 16=.scalar (Perturb.Sparse.Physical.encode o) := by
    rw [pass _ (by decide)];simp [a,Store.put,sign]
  obtain ⟨u,last,heap,hi,arg_,lo,up,rest⟩ := arrange_runs t _ _ _ _ low high rd rw_ left right sig_
    ((keep 46 (by decide)).trans zero)
  have all := Routine.seq_runs 46 (prepare.sound 46 prep).1 (Routine.seq_runs 46 run last)
  have room : t.size≤s.size+11 := run.output_size
  have sz : a.size=s.size := rfl
  refine ⟨u,post,b,q',all.mono (by decide) (by omega),⟨_,_,made,rfl,heap.symm⟩,
    by rw [heap];exact made.before,?_,by rw [heap];exact prior,⟨n,by rw [heap];exact added⟩,hi,
    (rest 20 (by decide) (by decide)).trans low,⟨d,e,v,w,by rw [heap];exact rd,left,
      by rw [heap];exact rw_,right,arg_,lo,up⟩,fun j hj ne => (rest j hj ne).trans (keep _ hj)⟩
  rw [heap,id_,show t.heap=z.heap from rfl,heap_]
  exact supported

end DCH.Primal.Physical.ChartIndex.Buckets.Seek
