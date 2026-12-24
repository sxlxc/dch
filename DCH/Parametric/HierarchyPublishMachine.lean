module

public import DCH.Parametric.HierarchyRepairMachine
import Mathlib.Tactic

/-! Publish an intermediate repair for the following ancestor. An
internal split allocates a sibling and returns both stable handles.
The physical key map for that sibling is chosen after allocation. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.HierarchyPublishMachine
open PointerMachine BTree BTree.Addressed.DirectoryMachine Merger.Physical.BridgeCode
open PageEditMachine (Kept Ref)
open PageResidentMachine (Effect Header item)
open PageRootMachine (Slot reserveArgs slotFields saveSibling)
open PageOverflowMachine (Packed)
open FingerTree.ReadCode.Block (Heap)
open scoped Classical

abbrev Mem := PointerMachine.Store 32 4
abbrev Code := Script 32 4

def reserve : Routine 32 4 := .seq 0 (reserveArgs.code 0)
  (.seq 0 ((MakeRecord.make 11 slotFields).bank 16) (saveSibling.code 0))
def returnPair : Code := ops [.assignment (.copy 23 0),.assignment (.copy 21 1)]
def both : Routine 32 4 := .seq 0 reserve (.seq 0 PageRootMachine.pair (returnPair.code 0))
def single : Routine 32 4 := .seq 0 PageResidentMachine.program (PageInsertMachine.clearRight.code 0)
def program : Routine 32 4 := .seq 0 (PageRootMachine.mark.code 0) (.branch (.equal 1 5) single both)

private theorem reserve_runs (s : Mem) {vertical contact} (vp : s.reg 30=.ptr vertical) (cp : s.reg 31=.ptr contact) :
    ∃ u a,reserve.Runs s u 22 (s.size+1) ∧ u.reg 21=.ptr a ∧ Slot u.heap a ∧ a∉s.heap.keys ∧
      Kept s.heap u.heap ∧ u.size=s.size+1 ∧ u.reg 0=s.reg 0 ∧ u.reg 1=s.reg 1 ∧ u.reg 20=s.reg 20 := by
  let t := ((s.put 9 .nil).put 7 (.ptr vertical)).put 8 (.ptr contact)
  have prep : reserveArgs.exec s=some t := by simp [PageRootMachine.reserveArgs,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,Function.update,t,vp,cp]
  let m := MakeRecord.made (t.base (K:=16)) 11 slotFields
  let a := QueryPageMachine.fresh s.heap
  let b := m.extend (t.extra (K:=16) (R:=16))
  let u := b.put 21 (.ptr a)
  let hdr := row .nil (.ptr vertical) (.ptr contact) .nil
  have typed : Header hdr := by
    refine ⟨⟨?_,⟨_,rfl⟩⟩,?_⟩
    · intro x;change Word.nil ≠ Word.scalar x;simp
    · intro l r i e;have bad := congrFun e 0;cases bad
  have bh : b.heap=s.heap.insert a hdr := by apply congrArg (s.heap.insert a);funext j;fin_cases j <;> rfl
  have run := (MakeRecord.make 11 slotFields).bank_runs (t.extra (K:=16) (R:=16))
    (MakeRecord.make_runs (t.base (K:=16)) 11 slotFields (by decide))
  rw [Store.extend_base] at run
  have ev : saveSibling.exec b=some u := rfl
  have tr := Routine.seq_runs 0 (reserveArgs.sound 0 prep).1 (Routine.seq_runs 0 run (saveSibling.sound 0 ev).1)
  have bs : b.size=s.size+1 := (QueryPageMachine.insert_fresh s.heap ((t.base (K:=16)).reg ∘ slotFields)).2
  exact ⟨u,a,tr.mono (by decide) (by change max s.size (max (s.size+1) b.size)≤_;omega),rfl,
    ⟨hdr,bh ▸ Finmap.lookup_insert _,typed⟩,fun h => Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ) h),
    bh ▸ (QueryPageMachine.insert_fresh ..).1,bs,rfl,rfl,rfl⟩

def next {α β : Type} (old fresh : RecordKeys.Store α→β) : Growth (RecordKeys.Store α) → Growth (RecordKeys.Item β)
  | .one p => .one (item (old p) p.dir)
  | .two p q => .two (item (old p) p.dir) (item (fresh q) q.dir)

def Outputs {β : Type} (addr : β→ℕ) (s : Mem) : Growth (RecordKeys.Item β) → Prop
  | .one a => s.reg 0=.ptr (addr a.data) ∧ s.reg 1=.nil ∧ PageCollectMachine.Indexed addr s.heap (.tip a)
  | .two a b => s.reg 0=.ptr (addr a.data) ∧ s.reg 1=.ptr (addr b.data) ∧
      PageCollectMachine.Indexed addr s.heap (.tip a) ∧ PageCollectMachine.Indexed addr s.heap (.tip b)

private theorem effect_pair {h r m k : Heap 4} {old sib} (keep : Kept h r) (fresh : sib∉h.keys)
    (a : Effect r m old) (b : Effect m k sib) : Effect h k old := by
  refine ⟨?_,fun ref => b.refs (a.refs (ref.mono keep)),fun dir => b.dirs (a.dirs (dir.mono keep)),
    fun i S rep => b.vertical i S (a.vertical i S (rep.mono keep)),
    fun i t rep => b.contact i t (a.contact i t (rep.mono keep))⟩
  intro i ne row read
  have ns : i≠sib := fun eq => fresh (eq ▸ Finmap.mem_of_lookup_eq_some read)
  exact b.frame _ ns _ (a.frame _ ne _ (keep _ _ read))

def rows {α : Type} : Growth α→ℕ | .one _ => 2 | .two .. => 5
def split {α : Type} : Growth α→Bool | .one _ => false | .two .. => true

/-- The returned ports are the physical argument list for the next
parent repair. All previously live rows other than the old resident
are preserved, including the caller's query indexes. -/
theorem publish_runs {α β : Type} (child : α→ℕ) (place : Option ℕ→β→ℕ)
    (old : RecordKeys.Store α→β) (fresh : ℕ→RecordKeys.Store α→β) (s : Mem) (stable : ℕ) (z : Growth (RecordKeys.Store α))
    (leftAt : ∀ key p, place key (old p)=stable) (rightAt : ∀ key p, place (some key) (fresh key p)=key)
    {vertical contact} (packed : Packed child (s.base (K:=2)) z)
    (slot : Slot s.heap stable) (ptr : s.reg 20=.ptr stable) (vp : s.reg 30=.ptr vertical) (cp : s.reg 31=.ptr contact) :
    ∃ u key,program.Runs s u 136 (s.size+5) ∧ Outputs (place key) u (next old (fresh (key.getD 0)) z) ∧
      Effect s.heap u.heap stable ∧ u.size=s.size+rows z ∧
      (∀ i,key=some i → i∉s.heap.keys) ∧ key.isSome=split z := by
  let t := s.put 5 .nil
  have mk : PageRootMachine.mark.exec s=some t := rfl
  have zero : t.reg 5=.nil := rfl
  cases z with
  | one a =>
    obtain ⟨i,atRoot,nil_,ref⟩ := packed
    have yes : (Comparison.equal 1 5).target t=some true := by simp [Comparison.target,show t.reg 1=.nil from nil_,zero]
    obtain ⟨hdr,hit,typed⟩ := slot.header
    have dest := leftAt none a
    obtain ⟨m,walk,out,res,eff,size,_⟩ := PageResidentMachine.publish_runs child (place none) t (old a) a.dir ref atRoot
      (dest ▸ hit) typed (dest ▸ ptr)
    let u := m.put 1 .nil
    have clear_ : PageInsertMachine.clearRight.exec m=some u := rfl
    have tr := Routine.seq_runs 0 (PageRootMachine.mark.sound 0 mk).1 (Routine.branch_runs (Q:=both) yes
      (Routine.seq_runs 0 walk (PageInsertMachine.clearRight.sound 0 clear_).1))
    have ms : m.size=s.size+2 := size
    exact ⟨u,none,tr.mono (by decide) (by change max s.size (max s.size (max (s.size+2) m.size))≤_;omega),
      ⟨out,rfl,res.indexed⟩,dest ▸ eff,ms,by simp,rfl⟩
  | two a b =>
    obtain ⟨i,j,l,r,refA,refB⟩ := packed
    have no : (Comparison.equal 1 5).target t=some false := by simp [Comparison.target,show t.reg 1=.ptr j from r,zero]
    obtain ⟨v,k,mkSlot,pk,sk,unused,keep,vs,vl,vr,vo⟩ := reserve_runs t vp cp
    let names := place (some k)
    have first : names (old a)=stable := leftAt _ _
    have second : names (fresh k b)=k := rightAt _ _
    obtain ⟨hdr,hit,_⟩ := slot.header
    have distinct : names (old a)≠names (fresh k b) := by
      rw [first,second];intro eq;exact unused (eq ▸ Finmap.mem_of_lookup_eq_some hit)
    obtain ⟨m,pub,left,right,handleA,handleB,_,ms,mid,ea,eb⟩ := PageRootMachine.pair_runs child names v
      (old a) (fresh k b) a b (refA.mono keep) (refB.mono keep) (vl.trans l) (vr.trans r)
      (first ▸ slot.mono keep) (by rw [second];exact sk) distinct (first ▸ vo.trans ptr) (by rw [second];exact pk)
    let u := (m.put 0 (.ptr (names (old a)))).put 1 (.ptr (names (fresh k b)))
    have ev : returnPair.exec m=some u := by simp [returnPair,ops,Script.exec,Atom.exec,Assignment.eval,u,
      Store.put,Function.update,handleA,handleB]
    have tr := Routine.seq_runs 0 (PageRootMachine.mark.sound 0 mk).1 (Routine.branch_runs (P:=single) no
      (Routine.seq_runs 0 mkSlot (Routine.seq_runs 0 pub (returnPair.sound 0 ev).1)))
    have sv : v.size=s.size+1 := vs
    have sm : m.size=v.size+4 := ms
    exact ⟨u,some k,tr.mono (by decide)
      (by change max s.size (max s.size (max (s.size+1) (max (v.size+4) m.size)))≤_;omega),
      ⟨rfl,rfl,left.indexed,right.indexed⟩,effect_pair keep unused (first ▸ ea) (by change Effect mid m.heap k;simpa only [second] using eb),
      by change m.size=s.size+5;omega,by intro i e;cases e;exact unused,rfl⟩

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.HierarchyPublishMachine
