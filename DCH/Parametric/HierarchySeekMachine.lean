module

public import DCH.Parametric.PageInsertMachine
public import DCH.Parametric.RecordExtent
import Mathlib.Tactic

/-! Descend through all levels of an addressed mutable hierarchy. The
historical low-key header links to each resident's update metadata, so a
child returned by a page search supplies the next page root. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.HierarchySeekMachine
open PointerMachine BTree BTree.Addressed.DirectoryMachine Merger.Physical.BridgeCode
open PageEditMachine (Kept Frames)
open PageCollectMachine (Indexed items)
open PageKeyMachine (Mem port CutAt)
open PageSeekMachine (Small small atPorts ports_run)
open FingerTree.ReadCode.Block (Heap)
open scoped Classical

abbrev Handles := (k : ℕ) → RecordKeys.Tree k → ℕ
abbrev Code := Script 32 4

def Held (h : Heap 4) (a : ℕ) (f : Fin 4) (w : Word) := ∃ r,h.lookup a=some r ∧ r f=w

theorem Held.mono {h k : Heap 4} {a f w} (rd : Held h a f w) (keep : Kept h k) : Held k a f w := by
  obtain ⟨r,lk,at_⟩ := rd;exact ⟨r,keep _ _ lk,at_⟩

/-- The fourth field belongs to the resident whose low key is stored in
this comparison header. A leaf has null there. -/
inductive Stored (addr slot : Handles) (fb : Row) (tag : Point→ℕ) (h : Heap 4) :
    (k : ℕ) → RecordKeys.Tree k → Word → Prop
  | leaf {t : RecordKeys.Tree 0} (next : Held h (slot 0 t) 3 .nil)
      (cut : CutAt h fb (slot 0 t) (.key t.2)) (valid : ∀z∈t.2.origin,z.Valid tag) :
      Stored addr slot fb tag h 0 t .nil
  | node {k} {t : RecordKeys.Tree (k+1)} {m i d cut lower upper} (point : Held h (slot (k+1) t) 3 (.ptr m))
      (header : h.lookup m=some (row (.ptr i) (.scalar (t.2.arity : ℝ)) lower upper))
      (page : PageSeekMachine.Stored (addr k) (slot k) fb tag h t.2.dir i d cut)
      {next : RecordKeys.Item (RecordKeys.Tree k) → Word}
      (below : ∀ e∈items t.2.dir,Stored addr slot fb tag h k e.data (next e)) :
      Stored addr slot fb tag h (k+1) t (.ptr m)

theorem Stored.mono {addr slot : Handles} {fb tag h out k t w} (rep : Stored addr slot fb tag h k t w)
    (keep : Kept h out) : Stored addr slot fb tag out k t w := by
  induction k generalizing w with
  | zero => cases rep with | leaf next cut valid => exact .leaf (next.mono keep) (cut.mono keep) valid
  | succ k ih =>
    cases rep with | node point header page below =>
      exact .node (point.mono keep) (keep _ _ header) (page.mono keep) (fun e hit => ih (below e hit))

theorem Stored.head {addr slot : Handles} {fb tag h k t w} (rep : Stored addr slot fb tag h k t w) :
    Held h (slot k t) 3 w := by cases rep <;> assumption

structure Frame where
  height : ℕ
  tree : RecordKeys.Tree (height+1)
  focus : RecordKeys.Page.Focus (RecordKeys.Tree height)

def frameRow (i : ℕ) (arity : ℕ) (path tail : Word) := row (.ptr i) (.scalar (arity : ℝ)) path tail

inductive Stack (addr : Handles) (h : Heap 4) : Word → List Frame → Prop
  | nil : Stack addr h .nil []
  | cons {a p fs y w} (rec_ : h.lookup a=some (frameRow (addr (p.height+1) p.tree) p.tree.2.arity y w))
      (zipper : Frames (addr p.height) h y p.focus.path) (rest : Stack addr h w fs) :
      Stack addr h (.ptr a) (p::fs)

theorem Stack.mono {addr h k w fs} (s : Stack addr h w fs) (keep : Kept h k) : Stack addr k w fs := by
  induction s with
  | nil => exact .nil
  | cons read zip _ ih => exact .cons (keep _ _ read) (zip.mono keep) ih

def descent (x : Key) : (k : ℕ) → RecordKeys.Tree k → List Frame → RecordKeys.Tree 0 × List Frame
  | 0,t,fs => (t,fs)
  | k+1,t,fs =>
    let f := (t.2.dir.seek x []).ret.1
    descent x k f.entry.data (⟨k,t,f⟩::fs)

def steps (x : Key) : (k : ℕ) → RecordKeys.Tree k → ℕ
  | 0,_ => 0
  | k+1,t => PageSeekMachine.visits x t.2.dir + 1 + steps x k (t.2.dir.seek x []).ret.1.entry.data

def flagWord (w : Word) : Word := if w=.nil then .scalar 1 else .nil
def mark : Code := .branch (.equal 18 29) (set 17 1) (assign (.clear 17))
def inspect : Code := .seq (load 19 3 18) mark
def begin_ : Code := .seq (ops [.assignment (.clear 28),.assignment (.clear 29)]) inspect
def enter : Code := ops [.read 18 0 4,.read 18 1 27,.assignment (.copy 22 0)]
def fields : Fin 4→Fin 16 := ![3,4,5,6]
def crumbs : Code := ops [.assignment (.copy 20 3),.assignment (.copy 27 4),.assignment (.copy 16 5),.assignment (.copy 28 6)]
def resume_ : Code := .seq (ops [.assignment (.copy 7 28),.assignment (.copy 0 20),.assignment (.copy 1 19)]) inspect
def push : Routine 32 4 := .seq 0 (crumbs.code 0) (.seq 0 ((MakeRecord.make 7 fields).bank 16) (resume_.code 0))
def body := Routine.seq (port 0) (atPorts (enter.code 0)) (.seq (port 0) PageSeekMachine.program (atPorts push))
def loop := Routine.repeatWhile (.equal (port 17) (port 29)) (port 0) body
def program := Routine.seq (port 0) (atPorts (begin_.code 0)) loop

def Ready (s : Small) (name slot arg : ℕ) (stack next : Word) :=
  s.reg 20=.ptr name ∧ s.reg 19=.ptr slot ∧ s.reg 22=.ptr arg ∧ s.reg 28=stack ∧
  s.reg 18=next ∧ s.reg 17=flagWord next ∧ s.reg 29=.nil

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
      u.reg 23=s.reg 23 ∧ u.reg 26=s.reg 26 := by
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
    ⟨rfl,rfl,query,rfl,rfl,rfl,nil_⟩,kept,bs,rfl,rfl⟩

def rate := PageKeyMachine.clock+84

def nodeTime (c v : ℕ) := enter.cost+1+((c+50)*v+26+1+38)
def walkTime (c : ℕ) (x : Key) : (k : ℕ) → RecordKeys.Tree k → ℕ
  | 0,_ => 1
  | k+1,t => nodeTime c (PageSeekMachine.visits x t.2.dir)+2+walkTime c x k (t.2.dir.seek x []).ret.1.entry.data

theorem walkTime_le (c : ℕ) (x : Key) (k : ℕ) (t : RecordKeys.Tree k) :
    walkTime c x k t ≤ (c+84)*steps x k t+1 := by
  induction k with
  | zero => simp [walkTime,steps]
  | succ k ih =>
    have rec_ := ih (t.2.dir.seek x []).ret.1.entry.data
    simp only [walkTime,nodeTime,steps,show enter.cost=6 by rfl,Nat.mul_add,Nat.mul_one] at ⊢
    simp only [Nat.add_mul] at rec_ ⊢
    omega

private theorem node_runs (addr slot : Handles) (fb : Row) (tag : Point→ℕ) (s : Mem) (x : Key)
    (k : ℕ) (t : RecordKeys.Tree (k+1)) {m i d cut arg w fs lower upper}
    (good : fb.Valid tag) (valid : ∀z∈x.origin,z.Valid tag) (input : CutAt s.heap fb arg (.key x))
    (header : s.heap.lookup m=some (row (.ptr i) (.scalar (t.2.arity : ℝ)) lower upper))
    (page : PageSeekMachine.Stored (addr k) (slot k) fb tag s.heap t.2.dir i d cut)
    {next : RecordKeys.Item (RecordKeys.Tree k) → Word}
    (below : ∀ e∈items t.2.dir,Stored addr slot fb tag s.heap k e.data (next e))
    (stack : Stack addr s.heap w fs) (ready : Ready (small s) (addr (k+1) t) (slot (k+1) t) arg w (.ptr m)) :
    let f := (t.2.dir.seek x []).ret.1
    let v := PageSeekMachine.visits x t.2.dir
    ∃ u j,body.Runs s u (nodeTime PageKeyMachine.clock v) (s.size+v+1) ∧
      Ready (small u) (addr k f.entry.data) (slot k f.entry.data) arg (.ptr j) (next f.entry) ∧
      Stack addr u.heap (.ptr j) (⟨k,t,f⟩::fs) ∧ Stored addr slot fb tag u.heap k f.entry.data (next f.entry) ∧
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
  obtain ⟨z,j,push_,crumb,final,back,zs,z23,z26⟩ := push_runs (small b)
    ((saved 20 (by decide)).trans atNode) (saved 27 (by decide)) zip ((saved 28 (by decide)).trans atHead)
    child raw ((saved 22 (by decide)).trans atX) ((saved 29 (by decide)).trans nil_) c.head
  obtain ⟨u,packed,ue⟩ := ports_run b push_
  have uh : u.heap=z.heap := congrArg (fun q : Small => q.heap) ue
  have size : u.size=z.size := congrArg (fun q : Small => q.size) ue
  have stay : Kept s.heap u.heap := fun i r read => uh ▸ back _ _ (keep i r read)
  have bsize : b.size=s.size+v := (show b.size=a.size+v from bs).trans (congrArg (·+v) za)
  have zsize : z.size=b.size+1 := zs
  have tr := Routine.seq_runs (port 0) begin_ (Routine.seq_runs (port 0) seek_ packed)
  refine ⟨u,j,tr.mono le_rfl ?_,ue ▸ final,Stack.cons (uh ▸ crumb) (frames.mono (uh ▸ back)) (stack.mono stay),
    c.mono (uh ▸ back),stay,by change u.size=s.size+v+1;omega,
    (congrArg (fun q : Small => q.reg 23) ue).trans (z23.trans (saved 23 (by decide))),
    (congrArg (fun q : Small => q.reg 26) ue).trans (z26.trans (saved 26 (by decide)))⟩
  change max s.size (max (a.size+v) (b.size+1))≤s.size+v+1
  rw [za,bsize]
  omega

private theorem loop_runs (addr slot : Handles) (fb : Row) (tag : Point→ℕ) (s : Mem) (x : Key)
    (k : ℕ) (t : RecordKeys.Tree k) {arg w next fs} (good : fb.Valid tag) (valid : ∀z∈x.origin,z.Valid tag)
    (input : CutAt s.heap fb arg (.key x)) (tree : Stored addr slot fb tag s.heap k t next)
    (stack : Stack addr s.heap w fs) (ready : Ready (small s) (addr k t) (slot k t) arg w next) :
    let path := descent x k t fs
    ∃ u h,loop.Runs s u (walkTime PageKeyMachine.clock x k t) (s.size+steps x k t) ∧
      Ready (small u) (addr 0 path.1) (slot 0 path.1) arg h .nil ∧ Stack addr u.heap h path.2 ∧
      CutAt u.heap fb (slot 0 path.1) (.key path.1.2) ∧ (∀z∈path.1.2.origin,z.Valid tag) ∧
      Kept s.heap u.heap ∧ u.size=s.size+steps x k t ∧ u.reg (port 23)=s.reg (port 23) ∧ u.reg (port 26)=s.reg (port 26) := by
  induction k generalizing s w next fs with
  | zero =>
    cases tree with | leaf next cut vv =>
      have no : (Comparison.equal (port 17) (port 29)).target s=some false := by
        simp [Comparison.target,show s.reg (port 17)=_ from ready.2.2.2.2.2.1,
          show s.reg (port 29)=_ from ready.2.2.2.2.2.2,flagWord]
      exact ⟨s,w,(Routine.while_done (reg:=port 0) (body:=body) no).mono (by simp [walkTime]) (by simp [steps]),
        ready,stack,cut,vv,fun _ _ lk => lk,by simp [steps],rfl,rfl⟩
  | succ k ih =>
    cases tree with | node loc header page below =>
      have yes : (Comparison.equal (port 17) (port 29)).target s=some true := by
        simp [Comparison.target,show s.reg (port 17)=_ from ready.2.2.2.2.2.1,
          show s.reg (port 29)=_ from ready.2.2.2.2.2.2,flagWord]
      obtain ⟨m,j,step,state,frames,child,km,ms,m23,m26⟩ := node_runs addr slot fb tag s x k t good valid input
        header page below stack ready
      let f := (t.2.dir.seek x []).ret.1
      let v := PageSeekMachine.visits x t.2.dir
      obtain ⟨u,h,run,out,stack_,raw,vv,ku,us,u23,u26⟩ := ih m f.entry.data (input.mono km) child frames state
      have tr := Routine.while_step yes step run
      have sizeM : m.size=s.size+v+1 := ms
      have sizeU : u.size=m.size+steps x k f.entry.data := us
      refine ⟨u,h,tr.mono le_rfl ?_,out,stack_,raw,vv,fun i r lk => ku i r (km i r lk),?_,u23.trans m23,u26.trans m26⟩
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
      Ready (small u) (addr 0 path.1) (slot 0 path.1) arg h .nil ∧ Stack addr u.heap h path.2 ∧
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
  obtain ⟨u,h,tr,ready,stack,raw,vv,keep,us,u23,u26⟩ := loop_runs addr slot fb tag m x k t good valid
    (heap ▸ input) (heap ▸ tree) Stack.nil state
  have all_ := Routine.seq_runs (port 0) pre tr
  exact ⟨u,h,all_.mono le_rfl (by change max s.size (m.size+steps x k t)≤_;omega),ready,stack,raw,vv,
    heap ▸ keep,by omega,u23.trans (congrArg (fun q : Small => q.reg 23) eq),u26.trans (congrArg (fun q : Small => q.reg 26) eq)⟩

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.HierarchySeekMachine
