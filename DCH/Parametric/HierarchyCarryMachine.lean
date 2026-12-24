module

public import DCH.Parametric.HierarchyKeyReplace
import Mathlib.Tactic

/-! Carry a repaired and, if needed, split resident into the next
ancestor. Physical resident addresses name logical trees in this
addressed implementation. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.HierarchyCarryMachine
open PointerMachine BTree BTree.Addressed.DirectoryMachine Merger.Physical.BridgeCode
open PageEditMachine (Kept)
open PageResidentMachine (Effect)
open PageCollectMachine (Indexed items)
open HierarchySeekMachine (Stack)
open HierarchyReplaceMachine (handle Live stack_after)
open HierarchyRepairMachine (Inputs entries)
open FingerTree.ReadCode.Block (Heap)
open scoped Classical

abbrev Mem := PointerMachine.Store 36 4
def addr := handle id
def program : Routine 36 4 := .seq 0 HierarchyRepairMachine.program
  (.seq 0 (HierarchyRepairMachine.rootArgs.code 0) (HierarchyPublishMachine.program.bank 4))

def packet {k} (old : ℕ) (key : Option ℕ) : Growth (RecordKeys.Store (RecordKeys.Tree k)) →
    Growth (RecordKeys.Item (RecordKeys.Tree (k+1))) :=
  HierarchyPublishMachine.next (fun a => (old,a)) (fun a => (key.getD 0,a))

theorem effect_before {h m k : Heap 4} {i} (keep : Kept h m) (eff : Effect m k i) : Effect h k i :=
  ⟨fun _ n _ rd => eff.frame _ n _ (keep _ _ rd),fun ref => eff.refs (ref.mono keep),
    fun dir => eff.dirs (dir.mono keep),fun j S rep => eff.vertical j S (rep.mono keep),
    fun j t rep => eff.contact j t (rep.mono keep)⟩

theorem live_other {h k : Heap 4} {old i} (eff : Effect h k old) (ne : i≠old) (slot : Live h i) : Live k i := by
  obtain ⟨r,d,lk,ty,link⟩ := slot.get;exact ⟨r,d,eff.frame _ ne _ lk,ty,link⟩

theorem indexed_other {α : Type} {names : α→ℕ} {h k : Heap 4} {old p} (eff : Effect h k old)
    (ne : ∀e∈items p, names e.data≠old) (idx : Indexed names h p) : Indexed names k p := by
  intro e hit
  obtain ⟨r,d,lk,edge,ref⟩ := idx e hit
  exact ⟨r,d,eff.frame _ (ne _ hit) _ lk,edge,eff.refs ref⟩

/-- Pop an arbitrary interior resident and actually publish its repaired
children. Newly returned identifiers are machine allocations. -/
theorem carry_runs (s : Mem) (g : ℕ) (k : ℕ) (t : RecordKeys.Tree (k+1))
    (f : RecordKeys.Page.Focus (RecordKeys.Tree k)) (z : Growth (RecordKeys.Item (RecordKeys.Tree k))) {i fs vertical contact}
    (input : Inputs (addr k) s z) (frame : Stack addr s.heap (.ptr i) (⟨k,t,f⟩::fs))
    (head : s.reg 32=.ptr i) (degree : s.reg 33=.scalar (g:ℝ))
    (siblings : ∀ j∈f.path,Indexed (addr k) s.heap (PageEditMachine.sibling j))
    (slot : Live s.heap t.1) (vp : s.reg 34=.ptr vertical) (cp : s.reg 35=.ptr contact) :
    let n := entries f z
    let pages := (t.2.repair g f z).ret
    ∃ u key w,program.Runs s u (120*f.path.length+776*n+392) (s.size+2*f.path.length+18*n+8) ∧
      Inputs (addr (k+1)) u (packet t.1 key pages) ∧ u.reg 32=w ∧ Stack addr u.heap w fs ∧
      Effect s.heap u.heap t.1 ∧ u.size≤s.size+2*f.path.length+18*n+8 ∧
      u.reg 33=s.reg 33 ∧ u.reg 34=s.reg 34 ∧ u.reg 35=s.reg 35 ∧
      (∀ a,key=some a → a∉s.heap.keys) ∧ key.isSome=HierarchyPublishMachine.split pages := by
  obtain ⟨m,w,repair,packed,parent,tail,frames,keep,space,md,mv,mc⟩ := HierarchyRepairMachine.repair_runs addr s g
    ⟨k,t,f⟩ z input frame head degree siblings
  let a := (m.put 30 (.ptr vertical)).put 31 (.ptr contact)
  have args : HierarchyRepairMachine.rootArgs.exec m=some a := by simp [HierarchyRepairMachine.rootArgs,ops,Script.exec,Atom.exec,
    Assignment.eval,Store.put,Function.update,a,mv.trans vp,mc.trans cp]
  let pages := (t.2.repair g f z).ret
  have px : PageOverflowMachine.Packed (addr k) ((a.base (K:=4)).base (K:=2)) pages := by
    change PageOverflowMachine.Packed (addr k) (m.base (K:=6)) pages at packed
    cases eq : pages <;> rw [eq] at packed <;> exact packed
  obtain ⟨hdr,d,rd,ty,link⟩ := slot.get
  obtain ⟨b,key,tr,out,eff,cost,free,kind⟩ := HierarchyPublishMachine.publish_runs (addr k) (fun _ => addr (k+1))
    (fun p => (t.1,p)) (fun i p => (i,p)) (a.base (K:=4)) t.1 pages (fun _ _ => rfl) (fun _ _ => rfl)
    px ⟨hdr,keep _ _ rd,ty⟩ parent rfl rfl
  let u := b.extend (a.extra (K:=4) (R:=32))
  have use := HierarchyPublishMachine.program.bank_runs (a.extra (K:=4) (R:=32)) tr
  rw [Store.extend_base] at use
  have run := Routine.seq_runs 0 repair (Routine.seq_runs 0 (HierarchyRepairMachine.rootArgs.sound 0 args).1 use)
  let d := f.path.length
  let n := entries f z
  have ms : m.size≤s.size+2*d+18*n+3 := space
  have us : u.size≤m.size+5 := by
    change b.size≤m.size+5
    rw [cost];change m.size+HierarchyPublishMachine.rows pages≤m.size+5
    exact Nat.add_le_add_left (by cases pages <;> simp [HierarchyPublishMachine.rows]) _
  have kept : Effect s.heap u.heap t.1 := effect_before keep eff
  refine ⟨u,key,w,run.mono ?_ ?_,?_,tail,stack_after frames (slot.mono keep) eff,kept,?_,md,mv,mc,?_,kind⟩
  · change 120*d+776*n+250+1+(4+1+136)≤120*d+776*n+392;omega
  · change max (s.size+2*d+18*n+3) (max m.size (m.size+5))≤s.size+2*d+18*n+8;omega
  · change HierarchyPublishMachine.Outputs (addr (k+1)) b (packet t.1 key pages) at out
    cases eq : packet t.1 key pages <;> rw [eq] at out <;> exact out
  · change u.size≤s.size+2*d+18*n+8;omega
  · intro j eq mem
    cases hit : s.heap.lookup j with
    | none => exact Finmap.lookup_eq_none.mp hit (Finmap.mem_keys.mp mem)
    | some r => exact free j eq (Finmap.mem_of_lookup_eq_some (keep _ _ hit))

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.HierarchyCarryMachine
