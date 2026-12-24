module

public import DCH.Hull.ChartBucketRisePatchForkTrace
import all DCH.Parametric.PageSeekMachine
import Mathlib.Tactic

/-! Every binary search returns a linear, unaliased list of scratch frames outside the input heap. -/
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


variable {α : Type} {h k : Heap 4} {old A : Finset ℕ} {head : Word}
  {fs : List (RecordKeys.Page.Frame α)} {f : RecordKeys.Page.Frame α}

def Scoped (h : Heap 4) (old : Finset ℕ) (head : Word) (fs : List (RecordKeys.Page.Frame α)) :=
  ∃ A,Raw h head fs A ∧ Disjoint A old

theorem raw_live (a : Raw h head fs A) : A ⊆ h.keys := by
  induction a with
  | nil => exact Finset.empty_subset _
  | cons lk _ _ ih => exact Finset.insert_subset (Finmap.mem_of_lookup_eq_some lk) ih

theorem kept_keys (keep : Kept h k) : h.keys ⊆ k.keys := by
  intro i mem
  obtain ⟨r,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp mem)
  exact Finmap.mem_of_lookup_eq_some (keep _ _ lk)

theorem raw_kept (keep : Kept h k) (a : Raw h head fs A) : Raw k head fs A := by
  apply a.move
  intro i mem
  obtain ⟨r,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (raw_live a mem))
  exact (keep _ _ lk).trans lk.symm

private theorem Scoped.add {addr : α → ℕ} {i : ℕ}
    (before : Scoped h old head fs) (sub : old ⊆ h.keys)
    (pass : Kept h k) (fresh : i=QueryPageMachine.fresh h)
    (link : ∃ v,k.lookup (QueryPageMachine.fresh h)=some v ∧ v 2=head)
    (frame : Frames addr k (.ptr i) (f::fs)) : Scoped k old (.ptr i) (f::fs) := by
  subst i
  have free : QueryPageMachine.fresh h ∉ h.keys :=
    fun mem => Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ) mem)
  obtain ⟨A,raw,off⟩ := before
  obtain ⟨v,read_,tail_⟩ := link
  cases frame with | @cons _ _ tail _ _ lk _ _ =>
    have eq : tail=head := (congrArg (fun z : Fin 4 → Word => z 2)
      (Option.some.inj (lk.symm.trans read_))).trans tail_
    subst tail
    exact ⟨_,.cons lk (fun mem => free (raw_live raw mem)) (raw_kept pass raw),
      Finset.disjoint_insert_left.mpr ⟨fun mem => free (sub mem),off⟩⟩

private theorem loop_fresh {α : Type} (addr slot : α → ℕ) (x : Key) (p : RecordKeys.Page α)
    (s : Mem) {fb : Row} {tag : Point→ℕ} {i d arg key fs head}
    (good : fb.Valid tag) (valid : ∀z∈x.origin,z.Valid tag) (input : CutAt s.heap fb arg (.key x))
    (tree : Stored addr slot fb tag s.heap p i d key) (frames : Frames addr s.heap head fs)
    (ready : State (small s) i arg head key)
    (before : Scoped s.heap old head fs) (sub : old⊆s.heap.keys)
    {after time peak} (call : loop.Runs s after time peak) :
    Scoped after.heap old (after.reg (port 5)) (p.seek x fs).ret.1.path := by
  induction p generalizing s i d arg key fs head after time peak with
  | tip e =>
    cases tree with | tip read raw vv ref =>
      have no : (Comparison.equal (port 12) (port 11)).target s=some false := by
        simp [Comparison.target,show s.reg (port 12)=_ from ready.2.2.2.2.1,
          show s.reg (port 11)=_ from ready.2.2.2.2.2.1,flagWord]
      rw [identical call (Routine.while_done (reg:=port 0) (body:=body) no),show s.reg (port 5)=_ from ready.2.2.1]
      exact before
  | fork lo hi a b l r il ir =>
    cases tree with | @fork _ _ _ _ _ _ _ _ key j k dl dr sl sr cut sv rd ref left right =>
      obtain ⟨m,h,step,st,fr,keep,sz,reg⟩ := fork_runs addr slot s x a b good valid input cut sv rd left right frames ready
      have yes : (Comparison.equal (port 12) (port 11)).target s=some true := by
        simp [Comparison.target,show s.reg (port 12)=_ from ready.2.2.2.2.1,
          show s.reg (port 11)=_ from ready.2.2.2.2.2.1,flagWord]
      have fresh := fork_fresh addr slot s x a b good valid input cut sv rd left right ready step
      have advanced := before.add sub keep
        (Word.ptr.inj ((show m.reg (port 5)=.ptr h from st.2.2.1).symm.trans fresh.1)) fresh.2 fr
      by_cases lt : (test (.key x) (.separator a b)).ret=.lt
      · simp only [goLeft,lt,decide_true,↓reduceIte] at st fr advanced
        obtain ⟨u,run,_⟩ := loop_runs addr slot x l m good valid (input.mono keep) (left.mono keep) fr st
        rw [identical call (Routine.while_step yes step run)]
        simp only [RecordKeys.Page.seek,lt,↓reduceIte]
        exact il m (input.mono keep) (left.mono keep) fr st advanced (sub.trans (kept_keys keep)) run
      · simp only [goLeft,lt,decide_false,Bool.false_eq_true,↓reduceIte] at st fr advanced
        obtain ⟨u,run,_⟩ := loop_runs addr slot x r m good valid (input.mono keep) (right.mono keep) fr st
        rw [identical call (Routine.while_step yes step run)]
        simp only [RecordKeys.Page.seek,lt,↓reduceIte]
        exact ir m (input.mono keep) (right.mono keep) fr st advanced (sub.trans (kept_keys keep)) run

theorem seek_fresh {α : Type} (addr slot : α → ℕ) (s : Mem) (x : Key) (p : RecordKeys.Page α)
    {fb : Row} {tag : Point→ℕ} {i d arg key} (good : fb.Valid tag) (valid : ∀z∈x.origin,z.Valid tag)
    (input : CutAt s.heap fb arg (.key x)) (tree : Stored addr slot fb tag s.heap p i d key)
    (root : s.reg (port 4)=.ptr i) (query : s.reg (port 0)=.ptr arg)
    {after time peak} (call : program.Runs s after time peak) :
    Scoped after.heap s.heap.keys (after.reg (port 16)) (p.seek x []).ret.1.path := by
  obtain ⟨r,lk,tag_,_⟩ := tree.get.1
  let t := (((small s).put 11 .nil).put 13 (.scalar 0)).put 5 .nil
  let b := (t.put 1 key).put 12 (flagWord key)
  have init : begin_.exec (small s)=some b := by
    have zero : (ops [.assignment (.clear 11),.assignment (.constant 0 13),.assignment (.clear 5)] : Code).exec (small s)=some t := rfl
    have load_ := inspect_exec t root lk rfl
    simpa only [begin_,Script.exec,zero,Option.bind_some,tag_] using load_
  obtain ⟨u,init_,same⟩ := ports_run s (begin_.sound 0 init).1
  have uh : u.heap=s.heap := congrArg (fun z : Small => z.heap) same
  have ready : State (small u) i arg .nil key := same ▸ (show State b i arg .nil key from ⟨root,query,rfl,rfl,rfl,rfl,rfl⟩)
  obtain ⟨v,run,⟨j,w,row_,cursor,stack,read,child,rawptr,raw,vv,frames⟩,keep,vs,regs⟩ :=
    loop_runs addr slot x p u good valid (uh ▸ input) (uh ▸ tree) Frames.nil ready
  let site := (p.seek x []).ret.1
  let out := (((small v).put 1 (.ptr (slot site.entry.data))).put 0 (.ptr (addr site.entry.data))).put 16 w
  have ev : answer.exec (small v)=some out := by
    simp [answer,ops,Script.exec,Atom.exec,Assignment.eval,show (small v).reg 4=.ptr j from cursor,
      show (small v).heap.lookup j=some row_ from read,show (small v).reg 5=w from stack,child,rawptr,out,site,Store.put,Function.update]
  obtain ⟨m,fin,eq⟩ := ports_run v (answer.sound 0 ev).1
  have mh : m.heap=v.heap := congrArg (fun z : Small => z.heap) eq
  have get (z : Fin 32) : m.reg (port z)=out.reg z := congrArg (fun q : Small => q.reg z) eq
  have tr := Routine.seq_runs (port 0) init_ (Routine.seq_runs (port 0) run fin)
  have scoped_ := loop_fresh (old:=s.heap.keys) addr slot x p u good valid (uh ▸ input) (uh ▸ tree)
    Frames.nil ready ⟨_,.nil,Finset.disjoint_empty_left _⟩ (by rw [uh]) run
  rw [identical call tr,mh,get 16]
  rw [stack] at scoped_
  exact scoped_

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.PageSeekMachine
