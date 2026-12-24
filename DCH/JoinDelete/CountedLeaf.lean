module

public import DCH.JoinDelete.ExtractorCalls
public import DCH.JoinDelete.PaidLeaf
import Mathlib.Tactic

/-! Constant-time deletion in a counted leaf. The leaf keeps a dedicated
header distinct from its occurrence thread and shared point bases. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.CountedLeaf
open PointerMachine FingerTree.Code Merger Merger.Physical Merger.Physical.BridgeCode SourceSplice ForkPath
open ExtractorMove (Mem Code)
open scoped Classical

def debit : Code := ops [.read 1 2 4,.assignment (.constant 1 5),.assignment (.arithmetic .sub 4 5 4),.write 1 2 4,.assignment (.copy 1 12),.assignment (.copy 0 15)]
def splice := Routine.seq 0 (debit.code 0) (.seq 0 (LeafRemove.program.bank 6) (leafReturn.code 0))
def afterDebit (m : Mem) (node n : ℕ) : Mem := ⟨(((((m.put 4 (.scalar (n+1 : ℕ))).put 5 (.scalar 1)).put 4 (.scalar n)).put 12 (.ptr node)).put 15 (m.reg 0)).reg,
  setField m.heap node 2 (.scalar n)⟩

structure Spliced (h k : Storage) (root : ℕ) (pre post : List Cell) (old : Cell) : Prop where
  keys : k.keys=h.keys
  thread : Thread k root (pre++post)
  count : FingerTree.Code.read k root 2=some (.scalar (pre++post).length)
  payload : ∀ c,HasPayload h c → HasPayload k c
  fields : ∀ i f,f≠1 → f≠8 → (i≠root ∨ f≠2) → FingerTree.Code.read k i f=FingerTree.Code.read h i f
  outside : ∀ i∉root::(pre++old::post).map Cell.addr,∀ f,FingerTree.Code.read k i f=FingerTree.Code.read h i f

private theorem spliced_runs (m : Mem) (root : ℕ) (pre post : List Cell) (v : Cell)
    (old : Thread m.heap root (pre++v::post))
    (count : FingerTree.Code.read m.heap root 2=some (.scalar (pre++v::post).length))
    (inverse : FingerTree.Code.read m.heap v.base 6=some (.ptr v.addr)) (base : m.reg 0=.ptr v.base) (node : m.reg 1=.ptr root) :
    ∃ n,splice.Runs m n 46 m.size ∧ Spliced m.heap n.heap root pre post v ∧ n.reg 0=.nil ∧ n.reg 2=.ptr v.addr ∧ n.reg 12=.ptr root ∧ n.reg 15=.ptr v.base := by
  let count' := (pre++post).length
  let u := afterDebit m root count'
  obtain ⟨row,lk,val⟩ := fetch count
  have length_ : (pre++v::post).length=count'+1 := by simp [count'];omega
  rw [length_] at val
  have change_ : debit.exec m=some u := by
    simp [debit,ops,Script.exec,Atom.exec,Assignment.eval,node,lk,val,Arithmetic.eval,u,afterDebit,setField,Store.put,Function.update]
  have headerLive := Finmap.mem_of_lookup_eq_some lk
  have same (i) (f) (ne : i≠root ∨ f≠2) : FingerTree.Code.read u.heap i f=FingerTree.Code.read m.heap i f :=
    SharedHandle.read_set_other _ _ _ _ _ _ ne
  have frame : Preserves m.heap u.heap 2 := by
    change Preserves m.heap (setField m.heap root 2 (.scalar count')) 2
    simpa [setField,lk] using (Preserves.edit lk 2 (.scalar count'))
  have src : Thread u.heap root (pre++v::post) := ⟨old.forward.copy (fun _ _ => same _ _ (.inr (by decide))),
    old.backward.copy (fun _ _ => same _ _ (.inr (by decide))),old.unique,frame.chain (by decide) (by decide) (by decide) old.cells⟩
  obtain ⟨k,del,ret,keep,own,fields,other,keys⟩ := LeafRemove.remove_framed (Store.base (K:=6) u) src base node ((same _ _ (.inr (by decide))).trans inverse)
  let w := k.extend (Store.extra (R:=10) (K:=6) u)
  let n := (w.put 2 (.ptr v.addr)).put 0 .nil
  have bare := LeafRemove.program.bank_runs (Store.extra (R:=10) (K:=6) u) del
  rw [Store.extend_base] at bare
  have finish : leafReturn.exec w=some n := by
    simp [leafReturn,ops,Script.exec,Atom.exec,Assignment.eval,show w.reg 6=.ptr v.addr from ret,n]
  have go := Routine.seq_runs 0 (debit.sound 0 change_).1 (Routine.seq_runs 0 bare (leafReturn.sound 0 finish).1)
  refine ⟨n,go.mono (by decide) ?_,⟨keys.trans frame.1.symm,keep,?count,?payload,?fields,?outside⟩,by simp [n,Store.put],by simp [n,Store.put,Function.update],by change u.reg 12=_;simp [u,afterDebit,Store.put,Function.update],by change u.reg 15=_;simp [u,afterDebit,Store.put,base]⟩
  · have sz : u.size=m.size := congrArg Finset.card frame.1.symm
    have ks : w.size≤u.size := bare.output_size
    change max m.size (max u.size w.size)≤m.size;omega
  case count =>
    change FingerTree.Code.read k.heap root 2=_
    rw [fields _ _ (by decide) (by decide)]
    change FingerTree.Code.read (setField m.heap root 2 (.scalar count')) root 2=_
    simp [set_read headerLive,count']
  case payload =>
    intro c initial
    obtain ⟨b,bl,x,y⟩ := initial.2
    obtain ⟨row',l',x'⟩ := fetch ((same c.base 0 (.inr (by decide))).trans
      (show FingerTree.Code.read m.heap c.base 0=some (.scalar c.point.1) by simp [FingerTree.Code.read,bl,x]))
    apply own
    exact ⟨(same _ _ (.inr (by decide))).trans initial.1,row',l',x',by simpa [FingerTree.Code.read,bl,l',y] using same c.base 1 (.inr (by decide))⟩
  case fields => exact fun i f n1 n8 safe => (fields i f n1 n8).trans (same i f safe)
  case outside => exact fun i missing f => (other i missing f).trans (same i f (.inl (fun eq => missing (eq ▸ List.mem_cons_self))))

def unlink : Code := .atom (.write 15 6 0)
def remove := Routine.seq 0 splice (unlink.code 0)

structure Cut (h k : Storage) (root : ℕ) (pre post : List Cell) (old : Cell) : Prop where
  before : ∃ u,Spliced h u root pre post old ∧ k=setField u old.base 6 .nil
  keys : k.keys=h.keys
  thread : Thread k root (pre++post)
  count : FingerTree.Code.read k root 2=some (.scalar (pre++post).length)
  inverse : FingerTree.Code.read k old.base 6=some .nil
  payload : ∀ c,HasPayload h c → HasPayload k c
  fields : ∀ i f,f≠1 → f≠8 → (i≠root ∨ f≠2) → (i≠old.base ∨ f≠6) → FingerTree.Code.read k i f=FingerTree.Code.read h i f
  outside : ∀ i∉old.base::root::(pre++old::post).map Cell.addr,∀ f,FingerTree.Code.read k i f=FingerTree.Code.read h i f

theorem remove_runs (m : Mem) (root : ℕ) (pre post : List Cell) (v : Cell)
    (old : Thread m.heap root (pre++v::post))
    (count : FingerTree.Code.read m.heap root 2=some (.scalar (pre++v::post).length))
    (inverse : FingerTree.Code.read m.heap v.base 6=some (.ptr v.addr)) (base : m.reg 0=.ptr v.base) (node : m.reg 1=.ptr root) :
    ∃ n,remove.Runs m n 48 m.size ∧ Cut m.heap n.heap root pre post v ∧ n.reg 0=.nil ∧ n.reg 2=.ptr v.addr ∧ n.reg 12=.ptr root := by
  obtain ⟨u,go,res,zero,ret,header,ptr_⟩ := spliced_runs m root pre post v old count inverse base node
  let n : Mem := ⟨u.reg,setField u.heap v.base 6 .nil⟩
  obtain ⟨r,lk,_,_⟩ := (res.payload v (Chain.hasPayload old.cells (by simp))).2
  have last : unlink.exec u=some n := by simp [unlink,Script.exec,Atom.exec,ptr_,zero,n,setField,lk]
  have frame : Preserves u.heap n.heap 6 := by simpa [n,setField,lk] using (Preserves.edit lk 6 .nil)
  have safe (i f) (hf : i≠v.base ∨ f≠6) : FingerTree.Code.read n.heap i f=FingerTree.Code.read u.heap i f := SharedHandle.read_set_other _ _ _ _ _ _ hf
  have thread : Thread n.heap root (pre++post) := ⟨res.thread.forward.copy fun i _ => safe i 1 (.inr (by decide)),
    res.thread.backward.copy fun i _ => safe i 8 (.inr (by decide)),res.thread.unique,frame.chain (by decide) (by decide) (by decide) res.thread.cells⟩
  refine ⟨n,(Routine.seq_runs 0 go (unlink.sound 0 last).1).mono (by decide) (max_le le_rfl go.output_size),
    ⟨⟨u.heap,res,rfl⟩,frame.1.symm.trans res.keys,thread,(safe _ 2 (.inr (by decide))).trans res.count,?inv,?payload,
    fun i f n1 n8 hs hb => (safe i f hb).trans (res.fields i f n1 n8 hs),?outside⟩,zero,ret,header⟩
  case inv => simp [n,set_read (Finmap.mem_of_lookup_eq_some lk)]
  case payload =>
    intro c initial
    obtain ⟨edge,row,stored,x,y⟩ := res.payload c initial
    obtain ⟨r',l',xx⟩ := fetch ((safe c.base 0 (.inr (by decide))).trans
      (show FingerTree.Code.read u.heap c.base 0=some (.scalar c.point.1) by simp [FingerTree.Code.read,stored,x]))
    exact ⟨(safe _ 0 (.inr (by decide))).trans edge,r',l',xx,by simpa [FingerTree.Code.read,l',stored,y] using safe c.base 1 (.inr (by decide))⟩
  case outside =>
    intro i no f
    have br : i≠v.base := fun eq => no (eq ▸ List.mem_cons_self)
    exact (safe _ f (.inl br)).trans (res.outside _ (fun hit => no (.tail _ hit)) _)

/-- A counted leaf implements the same charged entry for deletion, parent
replacement, and a temporary move. Its representation receives the concrete
new cut and the updated count. -/
theorem entry {σ} (ops : Operations σ) (live : Point→Bool) (d : Directory) (send : Bool) (logical : σ→Inputs→LocatorTable→Prop)
    (φ : σ→ℕ) (C cap : ℕ) (h : Storage) (pre post : List Cell) (v : Cell) (time units node : ℕ)
    (th : Thread h node (pre++v::post)) (count : FingerTree.Code.read h node 2=some (.scalar (pre++v::post).length))
    (points : (pre++v::post).map Cell.point=UpperChain ((pre++v::post).map Cell.point).toFinset)
    (base : v.base=d.base v.point) (inverse : FingerTree.Code.read h v.base 6=some (.ptr v.addr))
    (bottom : FingerTree.Code.read h v.addr 5=some .nil) :
    let a : TraversalState σ := ⟨.leaf ((pre++v::post).map Cell.point),time,units⟩
    let b : TraversalState σ := ⟨.leaf ((pre++post).map Cell.point),time,units+1⟩
    ∀ m : Mem,m.heap=h → m.size≤cap → m.reg 0=.ptr (d.base v.point) → m.reg 1=.ptr node →
      ∃ n,remove.Runs m n (clock b-clock a) cap ∧ clock a≤clock b ∧ Paid ops live .leaf logical φ C a v.point b (newlyVisible a.store b.store) ∧
        (send=true → Packet d n.heap (newlyVisible a.store b.store) (n.reg 0)) ∧ n.reg 2=.ptr v.addr ∧ Detached d n.heap v.point v.addr ∧
        Cut h n.heap node pre post v ∧ n.reg 12=.ptr node := by
  intro a b m heap size arg root
  subst h
  obtain ⟨n,run,cut,empty,ret,where_⟩ := remove_runs m node pre post v th count inverse (arg.trans (congrArg Word.ptr base.symm)) root
  let A := pre.map Cell.point
  let B := post.map Cell.point
  have canon : A++v.point::B=UpperChain (A++v.point::B).toFinset := by simpa [A,B] using points
  obtain ⟨shr,_⟩ := LeafRemove.erase_geometry _ _ _ live canon
  have nothing : newlyVisible (A++v.point::B).toFinset (A++B).toFinset=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro q hq present
    exact (of_decide_eq_true present) (canon ▸ List.mem_toFinset.mp (shr.subset (upperVertices_subset _ (mem_upperChain.mp hq))))
  have noNew : newlyVisible a.store b.store=[] := by simpa [a,b,TraversalState.store,Node.store,A,B] using nothing
  have checked : CheckedRun.atForm ops live .leaf a v.point b (newlyVisible a.store b.store) := by
    rw [noNew]
    apply CheckedRun.finish (t:=b) (u:=b) (xs:=[]) (v:=0) (d:=0) (g:=0)
    · simpa [a,b,A,B] using PathRun.leaf (ops:=ops) (left:=fun _ _ _ _ => False) (right:=fun _ _ _ _ => False) A B v.point time units
    · exact .nil
    · exact .keep (by simp [Form.Needs])
  have valid : a.tree.Valid logical := points
  have fee := paid_leaf_of_run (φ:=φ) (C:=C) valid checked
  have payload := cut.payload v (Chain.hasPayload th.cells (by simp))
  have data : HasPayload n.heap ⟨v.addr,d.base v.point,v.point⟩ := by simpa only [←base] using payload
  exact ⟨n,run.mono (by simp [clock,unitCost,a,b,Nat.mul_add];omega) size,fee.1,⟨checked,fee.2⟩,
    fun _ => noNew ▸ ⟨[],empty,trivial,rfl,by simp⟩,ret,⟨data,(cut.fields _ 5 (by decide) (by decide) (.inr (by decide)) (.inr (by decide))).trans bottom⟩,cut,where_⟩

theorem paid_entry {σ} (ops : Operations σ) (live : Point→Bool) (d : Directory) (send : Bool) (logical : σ→Inputs→LocatorTable→Prop)
    (φ : σ→ℕ) (C cap : ℕ) (h : Storage) (pre post : List Cell) (v : Cell) (time units node : ℕ)
    (th : Thread h node (pre++v::post)) (count : FingerTree.Code.read h node 2=some (.scalar (pre++v::post).length))
    (points : (pre++v::post).map Cell.point=UpperChain ((pre++v::post).map Cell.point).toFinset)
    (base : v.base=d.base v.point) (inverse : FingerTree.Code.read h v.base 6=some (.ptr v.addr))
    (bottom : FingerTree.Code.read h v.addr 5=some .nil) :
    ExtractorGate.PaidEntry remove send ops .leaf live d logical φ C cap h
      ⟨.leaf ((pre++v::post).map Cell.point),time,units⟩ v.point node v.addr
      (fun k b => Cut h k node pre post v ∧ b=⟨.leaf ((pre++post).map Cell.point),time,units+1⟩) := by
  intro m heap size arg root _
  obtain ⟨n,go,mon,paid,response,ret,pivot,cut,header⟩ :=
    entry ops live d send logical φ C cap h pre post v time units node th count points base inverse bottom m heap size arg root
  exact ⟨n,_,go,mon,paid,response,ret,pivot,⟨cut,rfl⟩,header⟩

end DCH.JoinDelete.Physical.CountedLeaf
