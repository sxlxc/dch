module

public import DCH.Incremental.WindowCandidate
public import DCH.Machine.RegisterBank
import all Batteries.Recycling.RBTree.Basic
import all Batteries.Recycling.RBTree.Depth
import Mathlib.Tactic

/-! Delete a whole hidden interval in its original increasing-column order.
Three saved registers hold its two nullable bounds and the evolving root.
The finite loop repeatedly searches the current tree, then erases the
reported key. No output stream or temporary heap records are necessary. -/
@[expose] public section
noncomputable section
namespace DCH.Incremental.WindowErase
open PointerMachine Merger.Physical.BridgeCode RBTree RBNode Columns.TreeMachine
open scoped Classical
abbrev Wide := Store (16+4) 4
abbrev WideCode := Script (16+4) 4

def loadBounds : WideCode := ops [.assignment (.copy 16 12),.assignment (.copy 17 13),
  .assignment (.copy 18 0),.assignment (.clear 15)]
def loaded (s : Wide) := (((s.put 12 (s.reg 16)).put 13 (s.reg 17)).put 0 (s.reg 18)).put 15 .nil

def inspect : Routine (16+4) 4 := .seq 0 (loadBounds.code 0) (.seq 0 (candidate.bank 4)
  ((assign (.clear 15) : WideCode).code 0))

theorem inspect_runs {ids h t} (read : Word → Nbr) (idx : Index (key ∘ read) ids h t) (s : Wide) (heap : s.heap=h)
    (l r : Option ℝ) (lo : s.reg 16=bound l) (hi : s.reg 17=bound r) (ptr : s.reg 18=root t) :
    ∃ u,inspect.Runs s u (candidateRate*(t.depth+1)+12) s.size ∧
      u.heap=h ∧ Selected u.base read ids (first l r (contents read t)) ∧
      u.reg 15=.nil ∧ u.reg 16=bound l ∧ u.reg 17=bound r ∧ u.reg 18=root t := by
  let m := loaded s
  obtain ⟨b,call,bh,result⟩ := candidate_runs read t m.base idx heap l r lo hi rfl ptr
  let z := b.extend (K:=4) (m.extra (R:=16))
  let u := z.put 15 .nil
  have bank : (candidate.bank 4).Runs m z (candidateRate*(t.depth+1)) m.size := by
    have lifted := candidate.bank_runs (m.extra (R:=16) (K:=4)) call
    rw [Store.extend_base] at lifted
    exact lifted
  have init := (loadBounds.sound 0 (show loadBounds.exec s=some m from rfl)).1
  have clear_ := ((assign (.clear 15) : WideCode).sound 0 (show _=some u from rfl)).1
  have run := Routine.seq_runs 0 init (Routine.seq_runs 0 bank clear_)
  have size : z.size=s.size := congrArg (fun h => h.keys.card) (bh.trans heap.symm)
  refine ⟨u,run.mono (by change 8+1+(candidateRate*(t.depth+1)+1+1)≤_;omega)
    (by change max s.size (max s.size z.size)≤s.size;simp [size]),bh,?_,rfl,lo,hi,ptr⟩
  cases e : first l r (contents read t) <;> rw [e] at result <;> exact result

def finishBatch : WideCode := set 19 1
def publishRoot : WideCode := ops [.assignment (.copy 0 18),.assignment (.clear 15),.assignment (.clear 19)]
def deleteNext : Routine (16+4) 4 := .seq 0 ((assign (.copy 18 0) : WideCode).code 0)
  (.seq 0 (deletion.bank 4) (publishRoot.code 0))

private theorem deleteNext_runs {ids h t} (read : Word → Nbr) (idx : Index (key ∘ read) ids h t) (s : Wide) (heap : s.heap=h)
    (v : Nbr) (sel : Selected s.base read ids (some v)) (ptr : s.reg 18=root t) :
    let w := erased t (key v) (key ∘ read)
    ∃ u,deleteNext.Runs s u (deletionRate*(t.depth+1)+10) s.size ∧ Index (key ∘ read) ids u.heap w ∧
      u.reg 18=root w ∧ u.reg 15=.nil ∧ u.reg 19=.nil ∧ u.reg 16=s.reg 16 ∧ u.reg 17=s.reg 17 ∧
      Outside h u.heap (names t) := by
  let m := s.put 0 (s.reg 18)
  obtain ⟨b,call,rt,out,frame⟩ := deletion_runs m.base (key v) (heap ▸ idx) ptr sel.2.2
  let z := b.extend (K:=4) (m.extra (R:=16))
  let u := ((z.put 18 (z.reg 0)).put 15 .nil).put 19 .nil
  have bank : (deletion.bank 4).Runs m z (deletionRate*(t.depth+1)) s.size := by
    have lifted := deletion.bank_runs (m.extra (R:=16) (K:=4)) call
    rw [Store.extend_base] at lifted
    exact lifted
  have start_ := ((assign (.copy 18 0) : WideCode).sound 0 (show _=some m from rfl)).1
  have end_ := (publishRoot.sound 0 (show publishRoot.exec z=some u from rfl)).1
  have run := Routine.seq_runs 0 start_ (Routine.seq_runs 0 bank end_)
  have size : z.size≤s.size := call.output_size
  exact ⟨u,run.mono (by change 1+1+(_+1+6)≤_;omega) (by omega),
    out,rt,rfl,rfl,rfl,rfl,heap ▸ frame⟩

def process : Routine (16+4) 4 := .seq 0 inspect (.branch (.equal 3 15) (finishBatch.code 0) deleteNext)
def running : Comparison (16+4) := .equal 19 15
def clearWindow : Routine (16+4) 4 := .repeatWhile running 0 process
def unit (n : ℕ) := (candidateRate+deletionRate+32)*(2*(n+1).log2+1)

/-- Every matching column pays for one search and one exact red-black
deletion. The last search detects the end of the interval. -/
theorem clearWindow_runs {ids} (read : Word → Nbr) (l r : Option ℝ) (xs : List Nbr) (n : ℕ)
    (t : AddressTree) (s : Wide) (idx : Index (key ∘ read) ids s.heap t)
    (pending_ : Pending l r (contents read t) xs) (cap : (contents read t).size≤n)
    (lo : s.reg 16=bound l) (hi : s.reg 17=bound r) (ptr : s.reg 18=root t) (zero : s.reg 15=.nil) (go : s.reg 19=.nil) :
    ∃ u w,clearWindow.Runs s u (unit n*(xs.length+1)+1) s.size ∧
      u.reg 18=root w ∧ Index (key ∘ read) ids u.heap w ∧ contents read w=(removeMany xs (contents read t)).1 ∧
      Outside s.heap u.heap (names t) ∧ u.reg 16=s.reg 16 ∧ u.reg 17=s.reg 17 ∧ names w⊆names t := by
  induction xs generalizing t s with
  | nil =>
    obtain ⟨b,search,mem,sel,bz,bl,br,bt⟩ := inspect_runs read idx s rfl l r lo hi ptr
    rw [pending_.first_eq] at sel
    have no : b.reg 3=.nil := sel
    let u := b.put 19 (.scalar 1)
    have done_ := (finishBatch.sound 0 (show finishBatch.exec b=some u from rfl)).1
    have branch_ := Routine.branch_runs (Q:=deleteNext) (show (Comparison.equal 3 15).target b=some true by
      simp [Comparison.target,no,bz]) done_
    have body := Routine.seq_runs 0 search branch_
    have stop : running.target u=some false := by simp [running,Comparison.target,u,Store.put,bz]
    have start_ : running.target s=some true := by simp [running,Comparison.target,go,zero]
    have walk := Routine.while_step start_ body (Routine.while_done (reg:=0) (body:=process) stop)
    have sz : b.size=s.size := congrArg (fun h => h.keys.card) mem
    have depth := pending_.wf.depth_bound
    rw [WriteMachine.contents_depth] at depth
    have log := (Nat.le_log2 (show n+1≠0 by omega)).mpr ((Nat.log2_self_le (show (contents read t).size+1≠0 by omega)).trans (Nat.add_le_add_right cap 1))
    have priced := Nat.mul_le_mul_left candidateRate (show t.depth+1≤2*(n+1).log2+1 by omega)
    refine ⟨u,t,walk.mono ?_ ?_,bt,mem ▸ idx,rfl,fun i _ => congrArg (fun h : FingerTree.ReadCode.Block.Heap 4 => h.lookup i) mem,bl.trans lo.symm,br.trans hi.symm,Finset.Subset.refl _⟩
    · change candidateRate*(t.depth+1)+12+1+(1+1)+2+1≤unit n*(0+1)+1
      unfold unit;nlinarith [Nat.zero_le (deletionRate*(2*(n+1).log2+1))]
    · change max (max s.size (max s.size (max b.size b.size))) (max b.size b.size)≤s.size;simp [sz]
  | cons v vs ih =>
    obtain ⟨b,search,bh,sel,bz,bl,br,bt⟩ := inspect_runs read idx s rfl l r lo hi ptr
    rw [pending_.first_eq] at sel
    have chosen : Selected b.base read ids (some v) := sel
    have live : b.reg 3≠.nil := by obtain ⟨a,_,e⟩ := chosen.1;change b.reg 3=.ptr a at e;rw [e];simp
    obtain ⟨m,cut,idx',mrt,mz,mg,ml,mr,fr⟩ := deleteNext_runs read idx b bh v chosen bt
    let mid := erased t (key v) (key ∘ read)
    have data : contents read mid=(remove (contents read t) v).1 :=
      (contents_erased read key (key v) t).trans (Columns.Tree.erase_spec (order v) (contents read t)).1.symm
    have ok := pending_.pop
    have sz := size_le_of_sub pending_.wf ok.wf (fun q h => ((remove_spec pending_.wf v).2.1 q |>.mp h).1)
    obtain ⟨u,w,rest,rt,out,model,frame,keepL,keepR,owned⟩ := ih mid m idx' (data ▸ ok) (data ▸ sz.trans cap)
      (ml.trans bl) (mr.trans br) mrt mz mg
    have branch_ := Routine.branch_runs (P:=finishBatch.code 0) (show (Comparison.equal 3 15).target b=some false by
      simp [Comparison.target,bz,live]) cut
    have body := Routine.seq_runs 0 search branch_
    have start_ : running.target s=some true := by simp [running,Comparison.target,go,zero]
    have walk := Routine.while_step start_ body rest
    have sb : b.size=s.size := congrArg (fun h => h.keys.card) bh
    have sm : m.size≤s.size := cut.output_size.trans sb.le
    have depth := pending_.wf.depth_bound
    rw [WriteMachine.contents_depth] at depth
    have log := (Nat.le_log2 (show n+1≠0 by omega)).mpr ((Nat.log2_self_le (show (contents read t).size+1≠0 by omega)).trans (Nat.add_le_add_right cap 1))
    have priced := Nat.mul_le_mul_left (candidateRate+deletionRate) (show t.depth+1≤2*(n+1).log2+1 by omega)
    refine ⟨u,w,walk.mono ?_ ?_,rt,out,?_,fr.compose frame (Finset.Subset.refl _) (erased_names ..),
      keepL.trans (ml.trans (bl.trans lo.symm)),keepR.trans (mr.trans (br.trans hi.symm)),owned.trans (erased_names ..)⟩
    · rw [List.length_cons,Nat.mul_succ (unit n) (vs.length+1)]
      unfold unit;nlinarith
    · omega
    · simpa only [removeMany,←data] using model

end DCH.Incremental.WindowErase
