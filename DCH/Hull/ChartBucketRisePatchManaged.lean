module

public import DCH.Hull.ChartBucketRisePatchPageTrace
import all DCH.Hull.ChartBucketCarryHeaders
import Mathlib.Tactic

/-! Separate search frames, including the intermediate binary paths, from every older path and resident row. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.HierarchySeekMachine.Headers
open PointerMachine BTree BTree.Addressed.DirectoryMachine Merger.Physical.BridgeCode
open PageEditMachine (Kept Frames)
open PageCollectMachine (Indexed items)
open PageKeyMachine (Mem port CutAt)
open PageSeekMachine (Small small atPorts ports_run)
open FingerTree.ReadCode.Block (Heap)
open scoped Classical

open DCH.Primal.Physical.ChartIndex.Buckets.PairPage (identical)
open DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch (Raw)
open PageSeekMachine (raw_live raw_kept)

inductive Managed (addr : Handles) (h : Heap 4) : Finset ℕ → Word → List Frame → Prop
  | nil {old} : Managed addr h old .nil []
  | cons {old i f fs cursor tail A}
      (free : i∉old) (rd : h.lookup i=some (frameRow (addr (f.height+1) f.tree) f.tree.2.arity cursor tail))
      (raw : Raw h cursor f.focus.path A) (off : Disjoint A (insert i old))
      (rest : Managed addr h (insert i (A ∪ old)) tail fs) : Managed addr h old (.ptr i) (f::fs)

theorem Managed.shift {addr h k old w fs B} (m : Managed addr h old w fs)
    (safe : ∀ i∈h.keys, i∈B → i∈old) (pass : ∀ i∈h.keys, i∉old → k.lookup i=h.lookup i) :
    Managed addr k B w fs := by
  induction m generalizing B with
  | nil => exact .nil
  | @cons old i f fs cursor tail A free rd raw off rest ih =>
    have ihit : i∈h.keys := Finmap.mem_of_lookup_eq_some rd
    refine .cons (fun mem => free (safe _ ihit mem)) ((pass _ ihit free).trans rd)
      (raw.move ?_) ?_ (ih ?_ ?_)
    · intro j hit
      exact pass _ (raw_live raw hit) (fun mem => Finset.disjoint_left.mp off hit (Finset.mem_insert_of_mem mem))
    · apply Finset.disjoint_left.mpr
      intro j hit mem
      exact Finset.disjoint_left.mp off hit (Finset.mem_insert.mpr ((Finset.mem_insert.mp mem).imp_right
        (safe _ (raw_live raw hit))))
    · intro j hit mem
      simp only [Finset.mem_insert,Finset.mem_union] at *
      exact mem.imp_right (Or.imp_right (safe _ hit))
    · intro j hit absent
      exact pass j hit fun mem => absent (Finset.mem_insert_of_mem (Finset.mem_union_right _ mem))

private theorem node_fresh (addr slot : Handles) (fb : Row) (tag : Point→ℕ) (s : Mem) (x : Key)
    (k : ℕ) (t : RecordKeys.Tree (k+1)) {m i d cut arg w fs lower upper}
    (good : fb.Valid tag) (valid : ∀z∈x.origin,z.Valid tag) (input : CutAt s.heap fb arg (.key x))
    (header : s.heap.lookup m=some (row (.ptr i) (.scalar (t.2.arity : ℝ)) lower upper))
    (page : PageSeekMachine.Stored (addr k) (slot k) fb tag s.heap t.2.dir i d cut)
    {next : RecordKeys.Item (RecordKeys.Tree k) → Word}
    (below : ∀ e∈items t.2.dir,Stored addr slot fb tag s.heap k e.data (next e))
    {old : Finset ℕ} (live : old⊆s.heap.keys) (before : Managed addr s.heap old w fs)
    (ready : Ready (small s) (addr (k+1) t) (slot (k+1) t) arg w (.ptr m))
    {after time peak} (call : body.Runs s after time peak) :
    Managed addr after.heap old (after.reg (port 28)) (⟨k,t,(t.2.dir.seek x []).ret.1⟩::fs) := by
  let f := (t.2.dir.seek x []).ret.1
  obtain ⟨atNode,_,atX,atHead,atMeta,_,nil_⟩ := ready
  let e := (((small s).put 4 (.ptr i)).put 27 (.scalar (t.2.arity : ℝ))).put 0 (.ptr arg)
  have ev : enter.exec (small s)=some e := by simp [enter,ops,Script.exec,Atom.exec,Assignment.eval,atMeta,
    show (small s).heap.lookup m=_ from header,atX,row,Store.put,Function.update,e]
  obtain ⟨a,begin_,ea⟩ := ports_run s (enter.sound 0 ev).1
  have ha : a.heap=s.heap := congrArg (fun q : Small => q.heap) ea
  have args (j : Fin 32) : a.reg (port j)=e.reg j := congrArg (fun q : Small => q.reg j) ea
  obtain ⟨b,path,seek_,child,raw,_,_,zip,frames,kept,bs,pass⟩ :=
    PageSeekMachine.seek_runs (addr k) (slot k) a x t.2.dir good valid (ha ▸ input) (ha ▸ page) (args 4) (args 0)
  have keep : Kept s.heap b.heap := ha ▸ kept
  have c := (below _ (PageInsertMachine.seek_items x t.2.dir []).1).mono keep
  have saved (j : Fin 32) (high : 17≤j.val) : (small b).reg j=e.reg j := (pass j high).trans (args j)
  obtain ⟨z,j,push_,crumb,final,back,zs,z23,z26,fresh⟩ := push_runs (small b)
    ((saved 20 (by decide)).trans atNode) (saved 27 (by decide)) zip ((saved 28 (by decide)).trans atHead)
    child raw ((saved 22 (by decide)).trans atX) ((saved 29 (by decide)).trans nil_) c.head
  obtain ⟨u,packed,ue⟩ := ports_run b push_
  have uh : u.heap=z.heap := congrArg (fun q : Small => q.heap) ue
  have stay : Kept s.heap u.heap := fun i r read => uh ▸ back _ _ (keep i r read)
  have absent : j∉s.heap.keys := fun mem => fresh (subset keep mem)
  have tr := Routine.seq_runs (port 0) begin_ (Routine.seq_runs (port 0) seek_ packed)
  have trace := PageSeekMachine.seek_fresh (addr k) (slot k) a x t.2.dir good valid
    (ha ▸ input) (ha ▸ page) (args 4) (args 0) seek_
  rw [zip,ha] at trace
  obtain ⟨A,raw_,off⟩ := trace
  have free : j∉A := fun mem => fresh (raw_live raw_ mem)
  have top : u.reg (port 28)=.ptr j := (congrArg (fun q : Small => q.reg 28) ue).trans final.2.2.2.1
  rw [identical call tr,top]
  refine .cons (fun mem => absent (live mem)) (uh ▸ crumb) (raw_kept (uh ▸ back) raw_)
    (Finset.disjoint_insert_right.mpr ⟨free,off.mono_right live⟩) (before.shift ?_ ?_)
  · intro i hit mem
    rcases Finset.mem_insert.mp mem with rfl|mem
    · exact False.elim (absent hit)
    exact (Finset.mem_union.mp mem).resolve_left fun member => Finset.disjoint_left.mp off member hit
  · intro i hit _
    obtain ⟨r,lk⟩ := Finmap.mem_iff.mp hit
    exact (stay _ _ lk).trans lk.symm

private theorem loop_fresh (addr slot : Handles) (fb : Row) (tag : Point→ℕ) (s : Mem) (x : Key)
    (k : ℕ) (t : RecordKeys.Tree k) {arg w next fs} (good : fb.Valid tag) (valid : ∀z∈x.origin,z.Valid tag)
    (input : CutAt s.heap fb arg (.key x)) (tree : Stored addr slot fb tag s.heap k t next)
    {old : Finset ℕ} (live : old⊆s.heap.keys) (keep_ : Chain addr s.heap old w fs)
    (stack : Stack addr s.heap w fs) (ready : Ready (small s) (addr k t) (slot k t) arg w next)
    (before : Managed addr s.heap old w fs)
    {after time peak} (call : loop.Runs s after time peak) :
    Managed addr after.heap old (after.reg (port 28)) (descent x k t fs).2 := by
  induction k generalizing s w next fs after time peak with
  | zero =>
    cases tree with | leaf next cut vv =>
      have no : (Comparison.equal (port 17) (port 29)).target s=some false := by
        simp [Comparison.target,show s.reg (port 17)=_ from ready.2.2.2.2.2.1,
          show s.reg (port 29)=_ from ready.2.2.2.2.2.2,flagWord]
      rw [identical call (Routine.while_done (reg:=port 0) (body:=body) no),show s.reg (port 28)=w from ready.2.2.2.1]
      exact before
  | succ k ih =>
    cases tree with | node loc header page below =>
      have yes : (Comparison.equal (port 17) (port 29)).target s=some true := by
        simp [Comparison.target,show s.reg (port 17)=_ from ready.2.2.2.2.2.1,
          show s.reg (port 29)=_ from ready.2.2.2.2.2.2,flagWord]
      obtain ⟨m,j,step,state,frames,chain,child,km,ms,m23,m26⟩ := node_runs addr slot fb tag s x k t good valid input
        header page below live keep_ stack ready
      let f := (t.2.dir.seek x []).ret.1
      have push_ := node_fresh addr slot fb tag s x k t good valid input header page below live before ready step
      rw [show m.reg (port 28)=.ptr j from state.2.2.2.1] at push_
      obtain ⟨u,h,run,_⟩ := loop_runs addr slot fb tag m x k f.entry.data good valid
        (input.mono km) child (live.trans (subset km)) chain frames state
      rw [identical call (Routine.while_step yes step run)]
      exact ih m f.entry.data (input.mono km) child (live.trans (subset km)) chain frames state push_ run

theorem descent_fresh (addr slot : Handles) (fb : Row) (tag : Point→ℕ) (s : Mem) (x : Key)
    (k : ℕ) (t : RecordKeys.Tree k) {arg next} (good : fb.Valid tag) (valid : ∀z∈x.origin,z.Valid tag)
    (input : CutAt s.heap fb arg (.key x)) (tree : Stored addr slot fb tag s.heap k t next)
    (atNode : s.reg (port 20)=.ptr (addr k t)) (atSlot : s.reg (port 19)=.ptr (slot k t))
    (query : s.reg (port 22)=.ptr arg)
    {after time peak} (call : program.Runs s after time peak) :
    Managed addr after.heap s.heap.keys (after.reg (port 28)) (descent x k t []).2 := by
  let b := ((small s).put 28 .nil).put 29 .nil
  let z := (b.put 18 next).put 17 (flagWord next)
  have init : begin_.exec (small s)=some z := by
    have reset : (ops [.assignment (.clear 28),.assignment (.clear 29)] : Code).exec (small s)=some b := rfl
    have ev := inspect_exec b atSlot tree.head rfl
    simpa only [begin_,Script.exec,reset,Option.bind_some] using ev
  obtain ⟨m,pre,eq⟩ := ports_run s (begin_.sound 0 init).1
  have heap : m.heap=s.heap := congrArg (fun q : Small => q.heap) eq
  have state : Ready (small m) (addr k t) (slot k t) arg .nil next :=
    eq ▸ (show Ready z _ _ _ _ _ from ⟨atNode,atSlot,query,rfl,rfl,rfl,rfl⟩)
  obtain ⟨u,h,tr,_⟩ := loop_runs (old:=s.heap.keys) addr slot fb tag m x k t good valid
    (heap ▸ input) (heap ▸ tree) (by rw [heap]) .nil Stack.nil state
  have all_ := Routine.seq_runs (port 0) pre tr
  rw [identical call all_]
  exact loop_fresh addr slot fb tag m x k t good valid (heap ▸ input) (heap ▸ tree)
    (by rw [heap]) .nil Stack.nil state .nil tr

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.HierarchySeekMachine.Headers
