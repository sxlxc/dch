module

public import DCH.Hull.ChartBucketRisePatchBuildTip
import Mathlib.Tactic

/-! Join preserves the two input regions and allocates four distinct live fork rows and one separate wrapper. All are outside the input heap. -/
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


open NavigationBuildMachine (joinArgs cutArgs navArgs)
open PageSeekMachine (kept_keys)

theorem Foot.mono (lay : Foot addr src h l p A) (keep : Kept h k) : Foot addr src k l p A := by
  apply lay.move _ (fun _ _ _ _ proof => proof)
  intro i hi
  obtain ⟨_,rd⟩ := Finmap.mem_iff.mp (lay.live hi)
  exact (keep _ _ rd).trans rd.symm

theorem join_new (s : Mem)
    (left_ : BuiltPage addr slot fb tag base s.heap l i A)
    (right_ : BuiltPage addr slot fb tag base s.heap r j B)
    (apart_ : Disjoint A B) (pass : Kept base s.heap)
    (lp : s.reg 0=.ptr i) (rp : s.reg 1=.ptr j)
    {after time peak} (done : NavigationBuildMachine.join.Runs s after time peak) :
    ∃ w C,after.reg 0=.ptr w ∧ BuiltPage addr slot fb tag base after.heap (.link l r) w (C∪(A∪B)) ∧
      Disjoint C s.heap.keys := by
  obtain ⟨L,lr,left,_⟩ := left_
  obtain ⟨R,rr,right,_⟩ := right_
  have lhs := left.binding pass
  have rhs := right.binding pass
  let a := (((((((s.put 16 (.ptr L.node)).put 17 (.ptr R.node)).put 18 (.ptr L.low)).put 19
    (.ptr R.high)).put 20 (.ptr L.high)).put 21 (.ptr R.low)).put 0 (.ptr L.descriptor)).put 1 (.ptr R.descriptor)
  have ev : joinArgs.exec s=some a := by
    simp [joinArgs,ops,Script.exec,Atom.exec,Store.put,Function.update,a,lp,rp,lr,rr,wrapRow,BTree.Addressed.DirectoryMachine.row]
  obtain ⟨m,d,link,dr,desc,km,sm⟩ := PageEditMachine.link_runs addr (a.base (K:=16)) l r
    ⟨_,_,_,lhs.desc,lhs.lower,lhs.upper,lhs.dir⟩ ⟨_,_,_,rhs.desc,rhs.lower,rhs.upper,rhs.dir⟩ rfl rfl
  obtain ⟨y,fd,fy,dy,dd,yy⟩ := link_data (a.base (K:=16)) lhs rhs rfl rfl link dr desc
  let b := m.extend (a.extra (R:=16) (K:=16))
  have run := PageEditMachine.link.bank_runs (a.extra (R:=16) (K:=16)) link
  rw [Store.extend_base] at run
  let c := ((((b.put 22 (.ptr d)).put 3 (.scalar 1)).put 4 (.ptr L.high)).put 5 (.ptr R.low)).put 6 .nil
  have cut_ : cutArgs.exec b=some c := by simp [cutArgs,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,Function.update,c,
    show b.reg 0=.ptr d from dr,show b.reg 20=.ptr L.high from rfl,show b.reg 21=.ptr R.low from rfl]
  obtain ⟨mkCut,cutRead,kc,sc⟩ := emit_runs c
  let v := NavigationBuildMachine.states c
  let x := free_ c.heap
  let n := (((v.put 3 (.ptr x)).put 4 (.ptr d)).put 5 (.ptr L.node)).put 6 (.ptr R.node)
  have setup : navArgs.exec v=some n := by simp [navArgs,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,Function.update,n,
    show v.reg 11=.ptr x from rfl,show v.reg 22=.ptr d from rfl,show v.reg 16=.ptr L.node from rfl,
    show v.reg 17=.ptr R.node from rfl]
  obtain ⟨mkNav,navRead,kn,sn⟩ := emit_runs n
  let t := NavigationBuildMachine.states n
  let nr := free_ n.heap
  obtain ⟨u,out,finish,at_,row_,ku,fu⟩ := wrap_new t (d:=d) (n:=nr) (l:=L.low) (r:=R.high) rfl rfl rfl rfl
  have full := Routine.seq_runs 0 (joinArgs.sound 0 ev).1 (Routine.seq_runs 0 run (Routine.seq_runs 0 (cutArgs.sound 0 cut_).1
    (Routine.seq_runs 0 mkCut (Routine.seq_runs 0 (navArgs.sound 0 setup).1 (Routine.seq_runs 0 mkNav finish)))))
  rw [identical done full]
  have keep : Kept s.heap t.heap := fun i r rd => kn _ _ (kc _ _ (km i r rd))
  have fm : x∉m.heap.keys := unused _
  have fn : nr∉v.heap.keys := unused _
  have fresh_x : x∉s.heap.keys := fun hit => fm (kept_keys km hit)
  have fresh_n : nr∉s.heap.keys := fun hit => fn (kept_keys kc (kept_keys km hit))
  have fresh : Disjoint (branchArea nr d x y) s.heap.keys := by
    simp only [branchArea,touch,Finset.disjoint_insert_left]
    exact ⟨fresh_n,fd,fresh_x,fy,Finset.disjoint_empty_left _⟩
  have md := Finmap.mem_of_lookup_eq_some dd
  have my := Finmap.mem_of_lookup_eq_some yy
  have cx : x∈v.heap.keys := Finmap.mem_of_lookup_eq_some cutRead
  have site : Site t.heap nr d x y L.node R.node :=
    ⟨navRead,⟨_,_,kn _ _ (kc _ _ dd)⟩,⟨_,_,kn _ _ cutRead⟩,⟨_,kn _ _ (kc _ _ yy)⟩,
      ⟨fun eq => fm (eq ▸ md),dy,fun eq => fm (eq.symm ▸ my)⟩,
      fun eq => fn (eq.symm ▸ kept_keys kc md),fun eq => fn (eq.symm ▸ cx),fun eq => fn (eq.symm ▸ kept_keys kc my)⟩
  have formed : Foot addr (Pin addr slot fb tag base) t.heap (.link l r) (L.pair R nr d y)
      (branchArea nr d x y ∪ (A∪B)) :=
    .fork (left.mono keep) (right.mono keep) site (kn _ _ cutRead) (kn _ _ (kc _ _ dd)) (kn _ _ (kc _ _ yy))
      (fresh.mono_right (Finset.union_subset left.live right.live)) apart_
  exact ⟨out,_,at_,⟨_,row_,formed.mono ku,fun hit => fu (formed.live hit)⟩,fresh⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
