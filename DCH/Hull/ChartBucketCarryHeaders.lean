module

public import DCH.Parametric.HierarchySeekMachine
import Mathlib.Tactic

/-! Strengthen the search stack postcondition of HierarchySeekMachine.
The frame rows are fresh, pairwise disjoint, and still point at exactly
the physical page and arity of each pending parent. -/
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


inductive Chain (addr : Handles) (h : Heap 4) : Finset ℕ → Word → List Frame → Prop
  | nil {old} : Chain addr h old .nil []
  | cons {old i f fs cursor tail}
      (free : i∉old) (rd : h.lookup i=some (frameRow (addr (f.height+1) f.tree) f.tree.2.arity cursor tail))
      (rest : Chain addr h (insert i old) tail fs) : Chain addr h old (.ptr i) (f::fs)

theorem Chain.mono {addr h k old w fs} (chain : Chain addr h old w fs) (keep : Kept h k) :
    Chain addr k old w fs := by
  induction chain with
  | nil => exact .nil
  | cons free rd _ ih => exact .cons free (keep _ _ rd) ih

theorem Chain.exclude {addr h old w fs i} (chain : Chain addr h old w fs) (absent : i∉h.keys) :
    Chain addr h (insert i old) w fs := by
  induction chain with
  | nil => exact .nil
  | @cons _ j _ _ _ _ free rd _ ih =>
    have ne : j≠i := fun eq => absent (eq ▸ Finmap.mem_of_lookup_eq_some rd)
    rw [Finset.insert_comm] at ih
    exact .cons (by simp [ne,free]) rd ih

theorem subset {h k : Heap 4} (keep : Kept h k) : h.keys⊆k.keys := by
  intro i mem
  obtain ⟨row,hit⟩ := Finmap.mem_iff.mp mem
  exact Finmap.mem_of_lookup_eq_some (keep _ _ hit)

private theorem inspect_exec (s : Small) {i next} (slot : s.reg 19=.ptr i) (rd : Held s.heap i 3 next)
    (nil_ : s.reg 29=.nil) : inspect.exec s=some ((s.put 18 next).put 17 (flagWord next)) := by
  obtain ⟨r,lk,val⟩ := rd
  by_cases z : next=.nil <;> simp [inspect,load,mark,assign,Merger.Physical.BridgeCode.set,flagWord,
    Script.exec,Atom.exec,Assignment.eval,Comparison.target,Store.put,Function.update,slot,lk,val,nil_,z]

private theorem push_runs (s : Small) {current arity : ℕ} {path tail child slot arg next}
    (c : s.reg 20=.ptr current) (ar : s.reg 27=.scalar (arity : ℝ)) (p : s.reg 16=path) (prev : s.reg 28=tail)
    (target : s.reg 0=.ptr child) (raw : s.reg 1=.ptr slot) (query : s.reg 22=.ptr arg) (nil_ : s.reg 29=.nil)
    (read : Held s.heap slot 3 next) :
    ∃ u f,push.Runs s u 38 (s.size+1) ∧ u.heap.lookup f=some (frameRow current arity path tail) ∧
      Ready u child slot arg (.ptr f) next ∧ Kept s.heap u.heap ∧ u.size=s.size+1 ∧
      u.reg 23=s.reg 23 ∧ u.reg 26=s.reg 26 ∧ f∉s.heap.keys := by
  let t := (((s.put 3 (.ptr current)).put 4 (.scalar (arity : ℝ))).put 5 path).put 6 tail
  have prep : crumbs.exec s=some t := by
    simp [crumbs,ops,Script.exec,Atom.exec,Assignment.eval,t,Store.put,Function.update,c,ar,p,prev]
  let m := MakeRecord.made (t.base (K:=16)) 7 fields
  let f := QueryPageMachine.fresh s.heap
  let b := m.extend (t.extra (K:=16) (R:=16))
  let z := ((b.put 28 (.ptr f)).put 20 (.ptr child)).put 19 (.ptr slot)
  let u := (z.put 18 next).put 17 (flagWord next)
  have vals : (t.base (K:=16)).reg ∘ fields=frameRow current arity path tail := by funext j;fin_cases j <;> rfl
  have bh : b.heap=s.heap.insert f (frameRow current arity path tail) := congrArg (s.heap.insert f) vals
  have kept : Kept s.heap b.heap := bh ▸ (QueryPageMachine.insert_fresh ..).1
  have bs : b.size=s.size+1 := (QueryPageMachine.insert_fresh s.heap ((t.base (K:=16)).reg ∘ fields)).2
  have cp : (ops [.assignment (.copy 7 28),.assignment (.copy 0 20),.assignment (.copy 1 19)] : Code).exec b=some z := by
    simp [ops,Script.exec,Atom.exec,Assignment.eval,Store.put,Function.update,z,show b.reg 7=.ptr f from rfl,
      show b.reg 0=.ptr child from target,show b.reg 1=.ptr slot from raw]
  have last_ : resume_.exec b=some u := by
    have run := inspect_exec z rfl (read.mono kept) nil_
    simpa only [resume_,Script.exec,cp,Option.bind_some] using run
  have make_ := (MakeRecord.make 7 fields).bank_runs (t.extra (K:=16) (R:=16))
    (MakeRecord.make_runs (t.base (K:=16)) 7 fields (by decide))
  rw [Store.extend_base] at make_
  have tr := Routine.seq_runs 0 (crumbs.sound 0 prep).1 (Routine.seq_runs 0 make_ (resume_.sound 0 last_).1)
  exact ⟨u,f,tr.mono (by decide) (by change max s.size (max (s.size+1) b.size)≤_;omega),bh ▸ Finmap.lookup_insert _,
    ⟨rfl,rfl,query,rfl,rfl,rfl,nil_⟩,kept,bs,rfl,rfl,fun hit => Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ) hit)⟩

private theorem node_runs (addr slot : Handles) (fb : Row) (tag : Point→ℕ) (s : Mem) (x : Key)
    (k : ℕ) (t : RecordKeys.Tree (k+1)) {m i d cut arg w fs lower upper}
    (good : fb.Valid tag) (valid : ∀z∈x.origin,z.Valid tag) (input : CutAt s.heap fb arg (.key x))
    (header : s.heap.lookup m=some (row (.ptr i) (.scalar (t.2.arity : ℝ)) lower upper))
    (page : PageSeekMachine.Stored (addr k) (slot k) fb tag s.heap t.2.dir i d cut)
    {next : RecordKeys.Item (RecordKeys.Tree k) → Word}
    (below : ∀ e∈items t.2.dir,Stored addr slot fb tag s.heap k e.data (next e))
    {old : Finset ℕ} (live : old⊆s.heap.keys) (keep_ : Chain addr s.heap old w fs)
    (stack : Stack addr s.heap w fs) (ready : Ready (small s) (addr (k+1) t) (slot (k+1) t) arg w (.ptr m)) :
    let f := (t.2.dir.seek x []).ret.1
    let v := PageSeekMachine.visits x t.2.dir
    ∃ u j,body.Runs s u (nodeTime PageKeyMachine.clock v) (s.size+v+1) ∧
      Ready (small u) (addr k f.entry.data) (slot k f.entry.data) arg (.ptr j) (next f.entry) ∧
      Stack addr u.heap (.ptr j) (⟨k,t,f⟩::fs) ∧ Chain addr u.heap old (.ptr j) (⟨k,t,f⟩::fs) ∧
      Stored addr slot fb tag u.heap k f.entry.data (next f.entry) ∧
      Kept s.heap u.heap ∧ u.size=s.size+v+1 ∧ u.reg (port 23)=s.reg (port 23) ∧ u.reg (port 26)=s.reg (port 26) := by
  let f := (t.2.dir.seek x []).ret.1
  let v := PageSeekMachine.visits x t.2.dir
  obtain ⟨atNode,_,atX,atHead,atMeta,_,nil_⟩ := ready
  let e := (((small s).put 4 (.ptr i)).put 27 (.scalar (t.2.arity : ℝ))).put 0 (.ptr arg)
  have ev : enter.exec (small s)=some e := by simp [enter,ops,Script.exec,Atom.exec,Assignment.eval,atMeta,
    show (small s).heap.lookup m=_ from header,atX,row,Store.put,Function.update,e]
  obtain ⟨a,begin_,ea⟩ := ports_run s (enter.sound 0 ev).1
  have ha : a.heap=s.heap := congrArg (fun q : Small => q.heap) ea
  have za : a.size=s.size := congrArg (fun q : Small => q.size) ea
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
  have size : u.size=z.size := congrArg (fun q : Small => q.size) ue
  have stay : Kept s.heap u.heap := fun i r read => uh ▸ back _ _ (keep i r read)
  have absent : j∉s.heap.keys := fun mem => fresh (subset keep mem)
  have bsize : b.size=s.size+v := (show b.size=a.size+v from bs).trans (congrArg (·+v) za)
  have zsize : z.size=b.size+1 := zs
  have tr := Routine.seq_runs (port 0) begin_ (Routine.seq_runs (port 0) seek_ packed)
  refine ⟨u,j,tr.mono le_rfl ?_,ue ▸ final,Stack.cons (uh ▸ crumb) (frames.mono (uh ▸ back)) (stack.mono stay),
    .cons (fun mem => absent (live mem)) (uh ▸ crumb) ((keep_.exclude absent).mono stay),
    c.mono (uh ▸ back),stay,by change u.size=s.size+v+1;omega,
    (congrArg (fun q : Small => q.reg 23) ue).trans (z23.trans (saved 23 (by decide))),
    (congrArg (fun q : Small => q.reg 26) ue).trans (z26.trans (saved 26 (by decide)))⟩
  change max s.size (max (a.size+v) (b.size+1))≤s.size+v+1
  rw [za,bsize]
  omega

private theorem loop_runs (addr slot : Handles) (fb : Row) (tag : Point→ℕ) (s : Mem) (x : Key)
    (k : ℕ) (t : RecordKeys.Tree k) {arg w next fs} (good : fb.Valid tag) (valid : ∀z∈x.origin,z.Valid tag)
    (input : CutAt s.heap fb arg (.key x)) (tree : Stored addr slot fb tag s.heap k t next)
    {old : Finset ℕ} (live : old⊆s.heap.keys) (keep_ : Chain addr s.heap old w fs)
    (stack : Stack addr s.heap w fs) (ready : Ready (small s) (addr k t) (slot k t) arg w next) :
    let path := descent x k t fs
    ∃ u h,loop.Runs s u (walkTime PageKeyMachine.clock x k t) (s.size+steps x k t) ∧
      Ready (small u) (addr 0 path.1) (slot 0 path.1) arg h .nil ∧ Stack addr u.heap h path.2 ∧ Chain addr u.heap old h path.2 ∧
      CutAt u.heap fb (slot 0 path.1) (.key path.1.2) ∧ (∀z∈path.1.2.origin,z.Valid tag) ∧
      Kept s.heap u.heap ∧ u.size=s.size+steps x k t ∧ u.reg (port 23)=s.reg (port 23) ∧ u.reg (port 26)=s.reg (port 26) := by
  induction k generalizing s w next fs with
  | zero =>
    cases tree with | leaf next cut vv =>
      have no : (Comparison.equal (port 17) (port 29)).target s=some false := by
        simp [Comparison.target,show s.reg (port 17)=_ from ready.2.2.2.2.2.1,
          show s.reg (port 29)=_ from ready.2.2.2.2.2.2,flagWord]
      exact ⟨s,w,(Routine.while_done (reg:=port 0) (body:=body) no).mono (by simp [walkTime]) (by simp [steps]),
        ready,stack,keep_,cut,vv,fun _ _ lk => lk,by simp [steps],rfl,rfl⟩
  | succ k ih =>
    cases tree with | node loc header page below =>
      have yes : (Comparison.equal (port 17) (port 29)).target s=some true := by
        simp [Comparison.target,show s.reg (port 17)=_ from ready.2.2.2.2.2.1,
          show s.reg (port 29)=_ from ready.2.2.2.2.2.2,flagWord]
      obtain ⟨m,j,step,state,frames,chain,child,km,ms,m23,m26⟩ := node_runs addr slot fb tag s x k t good valid input
        header page below live keep_ stack ready
      let f := (t.2.dir.seek x []).ret.1
      let v := PageSeekMachine.visits x t.2.dir
      obtain ⟨u,h,run,out,stack_,new_,raw,vv,ku,us,u23,u26⟩ := ih m f.entry.data (input.mono km) child (live.trans (subset km)) chain frames state
      have tr := Routine.while_step yes step run
      have sizeM : m.size=s.size+v+1 := ms
      have sizeU : u.size=m.size+steps x k f.entry.data := us
      refine ⟨u,h,tr.mono le_rfl ?_,out,stack_,new_,raw,vv,fun i r lk => ku i r (km i r lk),?_,u23.trans m23,u26.trans m26⟩
      · change max (max s.size (s.size+v+1)) (max m.size (m.size+steps x k f.entry.data))≤s.size+(v+1+steps x k f.entry.data);omega
      · change u.size=s.size+(v+1+steps x k f.entry.data);omega

/-- Run the full multi-level historical-key search. Each saved outer
frame names the stable resident, its arity and the physical intra-page
zipper produced at this very search. The innermost frame is at the head. -/
theorem descent_runs (addr slot : Handles) (fb : Row) (tag : Point→ℕ) (s : Mem) (x : Key)
    (k : ℕ) (t : RecordKeys.Tree k) {arg next} (good : fb.Valid tag) (valid : ∀z∈x.origin,z.Valid tag)
    (input : CutAt s.heap fb arg (.key x)) (tree : Stored addr slot fb tag s.heap k t next)
    (atNode : s.reg (port 20)=.ptr (addr k t)) (atSlot : s.reg (port 19)=.ptr (slot k t))
    (query : s.reg (port 22)=.ptr arg) :
    let path := descent x k t []
    ∃ u h,program.Runs s u (begin_.cost+1+walkTime PageKeyMachine.clock x k t) (s.size+steps x k t) ∧
      Ready (small u) (addr 0 path.1) (slot 0 path.1) arg h .nil ∧ Stack addr u.heap h path.2 ∧ Chain addr u.heap s.heap.keys h path.2 ∧
      CutAt u.heap fb (slot 0 path.1) (.key path.1.2) ∧ (∀z∈path.1.2.origin,z.Valid tag) ∧
      Kept s.heap u.heap ∧ u.size=s.size+steps x k t ∧ u.reg (port 23)=s.reg (port 23) ∧ u.reg (port 26)=s.reg (port 26) := by
  let b := ((small s).put 28 .nil).put 29 .nil
  let z := (b.put 18 next).put 17 (flagWord next)
  have init : begin_.exec (small s)=some z := by
    have reset : (ops [.assignment (.clear 28),.assignment (.clear 29)] : Code).exec (small s)=some b := rfl
    have ev := inspect_exec b atSlot tree.head rfl
    simpa only [begin_,Script.exec,reset,Option.bind_some] using ev
  obtain ⟨m,pre,eq⟩ := ports_run s (begin_.sound 0 init).1
  have heap : m.heap=s.heap := congrArg (fun q : Small => q.heap) eq
  have size : m.size=s.size := congrArg (fun q : Small => q.size) eq
  have state : Ready (small m) (addr k t) (slot k t) arg .nil next :=
    eq ▸ (show Ready z _ _ _ _ _ from ⟨atNode,atSlot,query,rfl,rfl,rfl,rfl⟩)
  obtain ⟨u,h,tr,ready,stack,chain,raw,vv,keep,us,u23,u26⟩ := loop_runs addr slot fb tag m x k t good valid
    (heap ▸ input) (heap ▸ tree) (by rw [heap]) .nil Stack.nil state
  have all_ := Routine.seq_runs (port 0) pre tr
  exact ⟨u,h,all_.mono le_rfl (by change max s.size (m.size+steps x k t)≤_;omega),ready,stack,chain,raw,vv,
    heap ▸ keep,by omega,u23.trans (congrArg (fun q : Small => q.reg 23) eq),u26.trans (congrArg (fun q : Small => q.reg 26) eq)⟩

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.HierarchySeekMachine.Headers
