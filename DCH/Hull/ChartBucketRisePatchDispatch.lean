module

public import DCH.Hull.ChartBucketRisePatchAreas
import all DCH.Parametric.NavigationTraversal
import Mathlib.Tactic

/-! Follow a single dispatch of the original postorder navigation builder. No additional machine instructions are inserted into the traversal. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationTraversal
open PointerMachine BTree BTree.Addressed.DirectoryMachine Merger.Physical.BridgeCode
open PageEditMachine (Kept)
open PageCollectMachine (items)
open NavigationBuildMachine (Wrapped Bounds)
open QueryPageMachine (directory)
open FingerTree.ReadCode.Block (Heap)
open scoped Classical


open DCH.Primal.Physical.ChartIndex.Buckets.PairPage (identical)
open DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch (BuiltPage join_new terminal_new)
open PageSeekMachine (kept_keys)
variable {α : Type} {addr slot : α→ℕ} {fb : Row} {tag : Point→ℕ}
  {base h k : Heap 4} {w v : Word} {A B old : Finset ℕ}
  {ts ts' : List (Option (RecordKeys.Page α))} {vs vs' : List (RecordKeys.Page α)}


theorem dispatch_areas (s : Mem) (jobs : Jobs addr slot fb tag s.heap w ts)
    (regs : ready s w v) (do_ : Move ts vs ts' vs')
    (external : Supplies addr slot fb tag base ts) (previous : Kept base s.heap)
    (results : Areas addr slot fb tag base s.heap v vs A)
    (live : old⊆s.heap.keys) (absent : Disjoint A old)
    {after time peak} (done : dispatch.Runs s after time peak) :
    ∃B,Areas addr slot fb tag base after.heap (after.reg 33) vs' B ∧ Disjoint B old := by
  cases do_ with
  | leaf e tasks values =>
    cases jobs with | @visit _ p i w ps read page _ bounds tail =>
      cases page with | tip cell =>
        let a := (s.put 0 (.ptr p)).put 32 w
        let b := a.put 2 .nil
        let c := b.put 0 (.ptr (addr e.data))
        have enter := takeJob.sound 0 (take_exec s regs.1 read)
        have key : readKey.exec a=some b := by simp [readKey,load,Script.exec,Atom.exec,a,b,Store.put,Function.update,cell,row]
        have child : readChild.exec b=some c := by simp [readChild,load,Script.exec,Atom.exec,a,b,c,Store.put,Function.update,cell,row]
        obtain ⟨m,n,make,ptr,built,keep,sz⟩ := NavigationBuildMachine.terminal_runs addr slot (c.base (K:=8)) e
          (bounds e List.mem_cons_self) rfl
        let d := m.extend (c.extra (K:=8) (R:=32))
        have build := NavigationBuildMachine.terminal.bank_runs (c.extra (K:=8) (R:=32)) make
        rw [Store.extend_base] at build
        obtain ⟨u,j,push_,at_,row_,back,us,pass⟩ := push_runs d 0 33 (by decide)
        have vkey : (Comparison.equal 2 35).target b=some true := by simp [Comparison.target,
          show b.reg 2=.nil from rfl,show b.reg 35=.nil from regs.2.2]
        have todo : (Comparison.equal 0 35).target a=some false := by simp [Comparison.target,
          show a.reg 0=.ptr p from rfl,show a.reg 35=.nil from regs.2.2]
        have run := Routine.seq_runs 0 enter.1 (Routine.branch_runs (P:=combine) todo (Routine.seq_runs 0 (readKey.sound 0 key).1
          (Routine.branch_runs (Q:=fork) vkey (Routine.seq_runs 0 (readChild.sound 0 child).1 (Routine.seq_runs 0 build push_)))))
        have stay : Kept s.heap u.heap := fun i r h => back _ _ (keep i r h)
        have head : d.reg 0=.ptr n := ptr
        have result : d.reg 33=v := regs.2.1
        rw [head,result] at row_
        obtain ⟨o,C,ow,page_,off⟩ := terminal_new (c.base (K:=8))
          (external _ List.mem_cons_self _ List.mem_cons_self) previous rfl make
        obtain rfl := Word.ptr.inj (ow.symm.trans ptr)
        rw [identical done run,at_]
        exact ⟨_,.cons row_ (page_.mono back) (results.mono stay) (off.mono_right results.live),
          Finset.disjoint_union_left.mpr ⟨off.mono_right live,absent⟩⟩
  | join l r tasks values =>
    cases jobs with | @join i w _ rd tail =>
      cases results with | @cons j nr _ rest _ R _ hr right rs top =>
        cases rs with | @cons j' nl _ bot _ L B hl left botReps lower =>
          let a := (s.put 0 .nil).put 32 w
          let b := (((a.put 1 (.ptr nr)).put 33 (.ptr j')).put 0 (.ptr nl)).put 33 bot
          have enter := takeJob.sound 0 (take_exec s regs.1 rd)
          have arg : popTwo.exec a=some b := by
            simp [popTwo,ops,Script.exec,Atom.exec,Store.put,Function.update,a,b,regs.2.1,hr,hl,stackRow,row]
          obtain ⟨m,n,combine_,ptr,built,keep,sz⟩ := NavigationBuildMachine.join_runs addr slot (b.base (K:=8)) l r (left.wrapped previous) (right.wrapped previous) rfl rfl
          let c := m.extend (b.extra (K:=8) (R:=32))
          have call := NavigationBuildMachine.join.bank_runs (b.extra (K:=8) (R:=32)) combine_
          rw [Store.extend_base] at call
          obtain ⟨u,j,push_,at_,row_,back,us,pass⟩ := push_runs c 0 33 (by decide)
          have todo : (Comparison.equal 0 35).target a=some true := by simp [Comparison.target,
            show a.reg 0=.nil from rfl,show a.reg 35=.nil from regs.2.2]
          have run := Routine.seq_runs 0 enter.1 (Routine.branch_runs (Q:=visit) todo
            (Routine.seq_runs 0 (popTwo.sound 0 arg).1 (Routine.seq_runs 0 call push_)))
          have stay : Kept s.heap u.heap := fun i r h => back _ _ (keep i r h)
          have head : c.reg 0=.ptr n := ptr
          have result : c.reg 33=bot := rfl
          rw [head,result] at row_
          obtain ⟨lr,rp⟩ := Finset.disjoint_union_right.mp top
          obtain ⟨o,C,ow,page_,off⟩ := join_new (b.base (K:=8)) left right lr.symm previous rfl rfl combine_
          obtain rfl := Word.ptr.inj (ow.symm.trans ptr)
          have free : Disjoint (C∪(L∪R)) B := Finset.disjoint_union_left.mpr
            ⟨off.mono_right botReps.live,Finset.disjoint_union_left.mpr ⟨lower,rp⟩⟩
          obtain ⟨r₀,more⟩ := Finset.disjoint_union_left.mp absent
          obtain ⟨l₀,b₀⟩ := Finset.disjoint_union_left.mp more
          rw [identical done run,at_]
          exact ⟨_,.cons row_ (page_.mono back) (botReps.mono stay) free,
            Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
              ⟨off.mono_right live,Finset.disjoint_union_left.mpr ⟨l₀,r₀⟩⟩,b₀⟩⟩
  | fork l r tasks values =>
    cases jobs with | @visit _ p i w ps read page canon bounds tail =>
      obtain ⟨lc,rc⟩ := Canonical.parts canon
      cases page with | @fork _ _ _ _ _ _ pl pr cut _ cell left right =>
          let a := (s.put 0 (.ptr p)).put 32 w
          let b := a.put 2 (.scalar cut.num)
          let c := (b.put 36 (.ptr pl)).put 37 (.ptr pr)
          have enter := takeJob.sound 0 (take_exec s regs.1 read)
          have key : readKey.exec a=some b := by simp [readKey,load,Script.exec,Atom.exec,a,b,Store.put,Function.update,cell,row]
          have children_ : children.exec b=some c := by simp [children,ops,Script.exec,Atom.exec,Store.put,Function.update,
            a,b,c,cell,row]
          obtain ⟨d,j,opJ,hj,jr,kj,dz,jpass⟩ := push_runs c 35 32 (by decide)
          obtain ⟨m,q,opR,hq,qr,kq,mz,qpass⟩ := push_runs d 37 32 (by decide)
          obtain ⟨u,z,opL,hz,zr,ku,uz,pass⟩ := push_runs m 36 32 (by decide)
          have todo : (Comparison.equal 0 35).target a=some false := by simp [Comparison.target,
            show a.reg 0=.ptr p from rfl,show a.reg 35=.nil from regs.2.2]
          have node : (Comparison.equal 2 35).target b=some false := by simp [Comparison.target,
            show b.reg 2=.scalar cut.num from rfl,show b.reg 35=.nil from regs.2.2]
          have run := Routine.seq_runs 0 enter.1 (Routine.branch_runs (P:=combine) todo (Routine.seq_runs 0 (readKey.sound 0 key).1
            (Routine.branch_runs (P:=leaf) node (Routine.seq_runs 0 (children.sound 0 children_).1 (Routine.seq_runs 0 opJ (Routine.seq_runs 0 opR opL))))))
          have stay : Kept s.heap u.heap := fun i r hit => ku _ _ (kq _ _ (kj i r hit))
          have reg : u.reg 33=v :=
            (pass 33 (by decide) (by decide)).trans ((qpass 33 (by decide) (by decide)).trans
              ((jpass 33 (by decide) (by decide)).trans regs.2.1))
          rw [identical done run,reg]
          exact ⟨_,results.mono stay,absent⟩

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationTraversal
