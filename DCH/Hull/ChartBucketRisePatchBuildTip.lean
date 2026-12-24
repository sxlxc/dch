module

public import DCH.Hull.ChartBucketRisePatchAnchor
import Mathlib.Tactic

/-! Recover the fresh leaf row and the child’s exact bound addresses from the terminal allocation trace. -/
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


open PairPage (mask mask_keep mask_lookup mask_keys)
open NavigationBuildMachine (Bounds)
open QueryPageMachine (directory)
open BTree.Addressed.DirectoryMachine (Stored)
local notation "nodes" => PageCollectMachine.items

variable {L R p : Ports} {src dst : Item α → Ports → ℕ → Prop} {A B : Finset ℕ}
  {base : Rows 4} {arg : ℕ} {e : Item α}


open NavigationBuildMachine (Wrapped wrapRow wrapArgs return_ wrap emit states emit_runs rowOf)
open QueryPageMachine (insert_fresh)
open PairPage (identical)
open BTree.Addressed.DirectoryMachine (row)
open Merger.Physical.BridgeCode (assign)
local notation "free_" => QueryPageMachine.fresh

theorem wrap_new (s : Mem) {d n l r}
    (desc : s.reg 22=.ptr d) (nav : s.reg 11=.ptr n) (low : s.reg 18=.ptr l) (high : s.reg 19=.ptr r) :
    ∃ u i,wrap.Runs s u 22 (s.size+1) ∧ u.reg 0=.ptr i ∧ u.heap.lookup i=some (wrapRow d n l r) ∧
      Kept s.heap u.heap ∧ i∉s.heap.keys := by
  let a := (((s.put 3 (.ptr d)).put 4 (.ptr n)).put 5 (.ptr l)).put 6 (.ptr r)
  have ev : wrapArgs.exec s=some a := by
    simp [wrapArgs,ops,Script.exec,Atom.exec,Assignment.eval,a,Store.put,Function.update,desc,nav,low,high]
  obtain ⟨run,rd,keep,size⟩ := emit_runs a
  let b := NavigationBuildMachine.states a
  let i := QueryPageMachine.fresh s.heap
  let u := b.put 0 (.ptr i)
  have cp : return_.exec b=some u := rfl
  have tr := Routine.seq_runs 0 (wrapArgs.sound 0 ev).1 (Routine.seq_runs 0 run (return_.sound 0 cp).1)
  exact ⟨u,i,tr.mono (by decide) (by change max s.size (max (s.size+1) b.size)≤_;have : b.size=s.size+1 := size;omega),
    rfl,rd,keep,unused _⟩

theorem terminal_new (s : Mem)
    (resident : Bounds addr slot fb tag base e) (pass : Kept base s.heap)
    (ptr : s.reg 0=.ptr (addr e.data))
    {after time peak} (done : NavigationBuildMachine.terminal.Runs s after time peak) :
    ∃ w A,after.reg 0=.ptr w ∧ BuiltPage addr slot fb tag base after.heap (.tip e) w A ∧
      Disjoint A s.heap.keys := by
  obtain ⟨pg,d,rd,link,ref⟩ := resident.indexed e List.mem_cons_self
  obtain ⟨hd,side,hi,⟨r,rr,base_⟩,⟨b,br,edge⟩,⟨m,mr,low⟩,⟨m',mr',high⟩,lower,upper,vl,vr⟩ := resident.get
  obtain rfl := Option.some.inj (rd.symm.trans rr)
  obtain rfl := Option.some.inj (mr.symm.trans mr')
  let a := ((s.put 7 (.ptr side)).put 1 (.ptr (slot e.data))).put 2 (.ptr hi)
  have prep : NavigationBuildMachine.boundsArgs.exec s=some a := by
    simp [NavigationBuildMachine.boundsArgs,ops,Script.exec,Atom.exec,Store.put,Function.update,ptr,
      pass _ _ rd,base_,pass _ _ br,edge,pass _ _ mr,low,high,a]
  have lo := lower
  obtain ⟨l,_,_,ll,kl,_⟩ := lower
  obtain ⟨r,_,_,rr,kr,_⟩ := upper
  let z := ((((((a.put 22 (.ptr d)).put 18 (.ptr l)).put 19 (.ptr r)).put 3 .nil).put 4 (.ptr d)).put
    5 (.ptr (addr e.data))).put 6 (.ptr (slot e.data))
  have ev : NavigationBuildMachine.tipArgs.exec a=some z := by
    simp [NavigationBuildMachine.tipArgs,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,Function.update,
      a,z,ptr,pass _ _ rd,link,pass _ _ ll,pass _ _ rr,BTree.Addressed.DirectoryMachine.row]
  obtain ⟨alloc,read,keep,sz⟩ := emit_runs z
  let t := NavigationBuildMachine.states z
  let n := free_ s.heap
  obtain ⟨u,i,pack,at_,row_,back,fresh⟩ := wrap_new t (d:=d) (n:=n) (l:=l) (r:=r) rfl rfl rfl rfl
  have tr := Routine.seq_runs 0 (NavigationBuildMachine.boundsArgs.sound 0 prep).1
    (Routine.seq_runs 0 (NavigationBuildMachine.tipArgs.sound 0 ev).1 (Routine.seq_runs 0 alloc pack))
  rw [identical done tr]
  obtain ⟨first,last,root,dd,fl,lr,dir⟩ := ref.read
  let p : Ports := ⟨n,d,l,r,first,last,root⟩
  have supply : Supply addr slot fb tag base e p (slot e.data) := ⟨rfl,dd,fl,lr,dir,kl,kr,lo,vl,vr⟩
  have pin : Pin addr slot fb tag base e p (slot e.data) :=
    ⟨supply,⟨_,rd,link⟩,hd,side,hi,⟨_,rd,base_⟩,⟨_,br,edge⟩,⟨_,mr,low⟩,⟨_,mr,high⟩,⟨_,ll,rfl⟩,⟨_,rr,rfl⟩⟩
  refine ⟨i,{n},at_,⟨p,row_,.tip (back _ _ read) pin,?_⟩,?_⟩
  · simp only [Finset.mem_singleton]
    exact fun eq => fresh (eq.symm ▸ Finmap.mem_of_lookup_eq_some read)
  · exact Finset.disjoint_singleton_left.mpr (unused _)

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
