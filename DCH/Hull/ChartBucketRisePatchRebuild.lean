module

public import DCH.Hull.ChartBucketRisePatchDispatch
import all DCH.Parametric.NavigationTraversal
import Mathlib.Tactic

/-! Exact layout and exclusivity of the new navigation records produced by the complete postorder reconstruction on an arbitrary height binary page. -/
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


private theorem loop_areas (s : Mem) {n out}
    (jobs : Jobs addr slot fb tag s.heap w ts) (regs : marked s w v) (plan : Schedule ts vs n out)
    (external : Supplies addr slot fb tag base ts) (previous : Kept base s.heap)
    (areas : Areas addr slot fb tag base s.heap v vs A) (live : old⊆s.heap.keys) (absent : Disjoint A old)
    {after time peak} (done : loop.Runs s after time peak) :
    ∃B,Areas addr slot fb tag base after.heap (after.reg 33) out B ∧ Disjoint B old := by
  induction plan generalizing s w v A after time peak with
  | done =>
    cases jobs with | nil =>
      have stop : (Comparison.equal 34 35).target s=some false := by
        simp [Comparison.target,regs.2,regs.1.2.2,HierarchySeekMachine.flagWord]
      rw [identical done (Routine.while_done (reg:=0) (body:=body) stop),regs.1.2.1]
      exact ⟨_,areas,absent⟩
  | @step ts vs ts' vs' n out op plan ih =>
    have ne := jobs_ptr jobs (nonempty op)
    have proceed : (Comparison.equal 34 35).target s=some true := by simp [Comparison.target,regs.2,regs.1.2.2,HierarchySeekMachine.flagWord,ne]
    obtain ⟨m,w',v',run,rep,todo,r,mk,sz⟩ := move_runs addr slot fb tag s jobs (areas.results previous) regs.1 op
    let a := m.put 34 (HierarchySeekMachine.flagWord w')
    have fl := flag.sound 0 (flag_exec m rep)
    have next : marked a w' v' := ⟨⟨rep.1,rep.2.1,rep.2.2⟩,rfl⟩
    obtain ⟨u,i,rest,_⟩ := loop_runs addr slot fb tag a todo r next plan
    have full := Routine.while_step proceed (Routine.seq_runs 0 run fl.1) rest
    obtain ⟨B,assembled,off⟩ := dispatch_areas s jobs regs.1 op external previous areas live absent run
    rw [rep.2.1] at assembled
    rw [identical done full]
    have prev : Kept base a.heap := fun i r rd => mk _ _ (previous i r rd)
    exact ih a todo next (external.next op) prev assembled (live.trans (kept_keys mk)) off rest

theorem rebuild_areas {α : Type} (addr slot : α→ℕ) (s : Mem) (p : RecordKeys.Page α) {fb tag root base}
    (stored : Stored (fun c => addr c.data) s.heap (directory p) root) (ptr : s.reg 0=.ptr root)
    (canonical : Canonical p) (bounds : ∀ e∈items p,NavigationBuildMachine.Bounds addr slot fb tag base e)
    (input : Kept base s.heap) {after time peak} (done : rebuild.Runs s after time peak) :
    ∃i A,after.reg 0=.ptr i ∧ BuiltPage addr slot fb tag base after.heap p i A ∧
      Disjoint A s.heap.keys := by
  let a := (((s.put 32 .nil).put 33 .nil).put 34 .nil).put 35 .nil
  have init : clear_.exec s=some a := rfl
  obtain ⟨m,j,make,head,cell,keep,size,high⟩ := push_runs a 0 32 (by decide)
  have row_ : m.heap.lookup j=some (stackRow (.ptr root) .nil) := by
    change m.heap.lookup j=some (stackRow (s.reg 0) .nil) at cell;simpa only [ptr] using cell
  have jobs : Jobs addr slot fb tag m.heap (.ptr j) [some p] :=
    .visit row_ (stored.mono keep) canonical (fun e hit => ((bounds e hit).mono input).mono keep) .nil
  have regs : marked m (.ptr j) .nil := ⟨⟨head,high 33 (by decide) (by decide),high 35 (by decide) (by decide)⟩,
    (high 34 (by decide) (by decide)).trans (by simp [a,HierarchySeekMachine.flagWord,Store.put,Function.update])⟩
  have plan : Schedule [some p] [] (count p) [p] := by simpa using schedule canonical [] [] (Schedule.done [p])
  obtain ⟨v,w,run,done_,res,back,sz⟩ := loop_runs addr slot fb tag m jobs .nil regs plan
  have external : Supplies addr slot fb tag base [some p] := by
    intro q mem
    simp only [List.mem_singleton,Option.some.injEq] at mem
    exact mem ▸ bounds
  have previous : Kept base m.heap := fun i r rd => keep _ _ (input i r rd)
  obtain ⟨A,built,off⟩ := loop_areas m jobs regs plan external previous .nil
    (show s.heap.keys⊆m.heap.keys from kept_keys keep) (Finset.disjoint_empty_left _) run
  rw [done_.1.2.1] at built
  cases built with | @cons h i _ _ _ A _ rd laid tail _ =>
    cases tail
    let u := v.put 0 (.ptr i)
    have get : finish.exec v=some u := by simp [finish,load,Script.exec,Atom.exec,u,done_.1.2.1,rd,stackRow,row]
    have tr := Routine.seq_runs 0 (clear_.sound 0 init).1 (Routine.seq_runs 0 make (Routine.seq_runs 0 run (finish.sound 0 get).1))
    rw [identical done tr]
    exact ⟨i,A,rfl,laid,(Finset.disjoint_union_left.mp off).1⟩

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationTraversal
