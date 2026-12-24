module

public import DCH.Hull.ChartBucketRisePatchRaw
import all DCH.Parametric.PageSeekMachine
import Mathlib.Tactic

/-! The original binary search proof identifies the stored sibling but
forgets the identity of its frame. Recover the exact allocation address
by determinism of the matching comparison and push. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.PageSeekMachine
open PointerMachine BTree BTree.Addressed.DirectoryMachine Merger.Physical.BridgeCode
open PageEditMachine (Kept Ref Frames)
open PageKeyMachine (Width Mem port CutAt)
open FingerTree.ReadCode.Block (Heap)
open FingerTree.Code.Flow
open scoped Classical

open DCH.Primal.Physical.ChartIndex.Buckets.PairPage (identical)
open DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch (Raw)

private theorem descend_fresh {α : Type} (s : Small) (f : RecordKeys.Page.Frame α)
    {i cut d j k dest sib next head arg} (left : Bool)
    (parent : s.heap.lookup i=some (nodeRow (.ptr cut) d (.ptr j) (.ptr k)))
    (sibling : ∃ r,s.heap.lookup (if left then k else j)=some r ∧ r 1=.ptr sib)
    (child : ∃ r,s.heap.lookup (if left then j else k)=some r ∧ r 0=next)
    (side : PageEditMachine.side f=if left then .nil else .scalar 1)
    (ready : State s i arg head (.ptr cut))
    (test : (Comparison.less 2 13).target s=some left)
    (ids : dest=if left then j else k)
    {after time peak} (done : descend.Runs s after time peak) :
    after.reg 5=.ptr (QueryPageMachine.fresh s.heap) ∧
    ∃ v,after.heap.lookup (QueryPageMachine.fresh s.heap)=some v ∧ v 2=head := by
  obtain ⟨r,sr,sibD⟩ := sibling
  obtain ⟨c,cr,tag⟩ := child
  obtain ⟨rt,query,stack,_,_,z,zero⟩ := ready
  let alt := if left then k else j
  let v := (((s.put 8 (.ptr dest)).put 9 (.ptr alt)).put 9 (.ptr sib)).put 10 (PageEditMachine.side f)
  have ev : route.exec s=some v := by
    cases left <;> simp [route,Script.exec,test,choose,ops,Atom.exec,Assignment.eval,rt,parent,nodeRow,row,
      alt,v,side,ids,sr,sibD,Store.put,Function.update] at *
  let m := MakeRecord.made (v.base (K:=16)) 7 fields
  let b := m.extend (v.extra (K:=16) (R:=16))
  let h := QueryPageMachine.fresh s.heap
  have words : (v.base (K:=16)).reg ∘ fields=row (PageEditMachine.side f) (.ptr sib) head .nil := by
    funext j;fin_cases j <;> first | rfl | exact stack | exact z
  have bh : b.heap=s.heap.insert h (row (PageEditMachine.side f) (.ptr sib) head .nil) := congrArg (s.heap.insert h) words
  have keep : Kept s.heap b.heap := bh ▸ (QueryPageMachine.insert_fresh ..).1
  have live := keep _ _ cr
  let w := (b.put 5 (.ptr h)).put 4 (.ptr dest)
  let u := (w.put 1 next).put 12 (flagWord next)
  have advance_ : advance.exec b=some u := by
    have prev : (ops [.assignment (.copy 7 5),.assignment (.copy 8 4)] : Code).exec b=some w := rfl
    have finish := inspect_exec w rfl (ids ▸ live) z
    simpa only [advance,Script.exec,prev,Option.bind_some,tag] using finish
  have make_ := (MakeRecord.make 7 fields).bank_runs (v.extra (K:=16) (R:=16))
    (MakeRecord.make_runs (v.base (K:=16)) 7 fields (by decide))
  rw [Store.extend_base] at make_
  have go := Routine.seq_runs 0 (route.sound 0 ev).1
    (Routine.seq_runs 0 make_ (advance.sound 0 advance_).1)
  rw [identical done go]
  exact ⟨rfl,_,show b.heap.lookup h=some (row (PageEditMachine.side f) (.ptr sib) head .nil) by
    rw [bh];exact Finmap.lookup_insert _,rfl⟩

theorem fork_fresh {α : Type} (addr slot : α → ℕ) (s : Mem) (x a b : Key)
    {l r : RecordKeys.Page α} {fb tag i d arg key j k dl dr sl sr head}
    (good : fb.Valid tag) (valid : ∀z∈x.origin,z.Valid tag) (input : CutAt s.heap fb arg (.key x))
    (sep : CutAt s.heap fb key (.separator a b)) (sv : ∀z∈(Cut.separator a b).origin,z.Valid tag)
    (parent : s.heap.lookup i=some (nodeRow (.ptr key) d (.ptr j) (.ptr k)))
    (left : Stored addr slot fb tag s.heap l j dl sl) (right : Stored addr slot fb tag s.heap r k dr sr)
    (ready : State (small s) i arg head (.ptr key))
    {after time peak} (done : body.Runs s after time peak) :
    after.reg (port 5)=.ptr (QueryPageMachine.fresh s.heap) ∧
    ∃ v,after.heap.lookup (QueryPageMachine.fresh s.heap)=some v ∧ v 2=head := by
  let left_ := goLeft x a b
  let f : RecordKeys.Page.Frame α := if left_ then .left r else .right l
  obtain ⟨m,cmp,stable,result,pass⟩ := PageKeyMachine.compare_runs s (.key x) (.separator a b) fb tag
    good valid sv input sep ready.2.1 ready.2.2.2.1
  have state := state_after ready pass
  have decide_ : (Comparison.less 2 13).target (small m)=some left_ := by
    change (small m).reg 2=_ at result
    simp only [Comparison.target,result,state.2.2.2.2.2.2]
    cases o : (test (.key x) (.separator a b)).ret <;> norm_num [left_,goLeft,o,Perturb.Sparse.Physical.encode]
  let sibling := if left_ then dr else dl
  have sib : ∃ w,m.heap.lookup (if left_ then k else j)=some w ∧ w 1=.ptr sibling := by
    rw [stable];cases h : left_ <;> simp [sibling,h]
    · obtain ⟨w,lk,_,d⟩ := left.get.1;exact ⟨w,lk,d⟩
    · obtain ⟨w,lk,_,d⟩ := right.get.1;exact ⟨w,lk,d⟩
  have ch : ∃ w,m.heap.lookup (if left_ then j else k)=some w ∧ w 0=(if left_ then sl else sr) := by
    rw [stable];cases h : left_ <;> simp
    · obtain ⟨w,lk,root,_⟩ := right.get.1;exact ⟨w,lk,root⟩
    · obtain ⟨w,lk,root,_⟩ := left.get.1;exact ⟨w,lk,root⟩
  have side : PageEditMachine.side f=if left_ then .nil else .scalar 1 := by cases h : left_ <;> simp [f,h,PageEditMachine.side]
  obtain ⟨z,_,step,_⟩ := descend_runs (small m) f left_ (stable ▸ parent) sib ch side state decide_ rfl
  obtain ⟨u,run,out⟩ := ports_run m step
  have fresh := descend_fresh (small m) f left_ (stable ▸ parent) sib ch side state decide_
    (dest:=if left_ then j else k) rfl step
  have same := identical done (Routine.seq_runs (port 0) cmp run)
  obtain ⟨top,v,rd,t⟩ := fresh
  have uh : u.heap=z.heap := congrArg (fun w : Small => w.heap) out
  have mh : (small m).heap=s.heap := stable
  rw [mh] at top rd
  rw [same,uh]
  exact ⟨(congrArg (fun w : Small => w.reg 5) out).trans top,v,rd,t⟩

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.PageSeekMachine
