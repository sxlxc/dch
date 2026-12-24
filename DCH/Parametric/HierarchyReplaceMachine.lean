module

public import DCH.Parametric.HierarchyPublishMachine
import Mathlib.Tactic

/-! Propagate a single changed child to the root. Once a split fits the
receiving page every remaining ancestor has this form. The program
follows and pops the physical continuation, rebuilding and publishing
the resident at each level. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.HierarchyReplaceMachine
open PointerMachine BTree BTree.Addressed.DirectoryMachine Merger.Physical.BridgeCode
open PageEditMachine (Kept Frames Ref)
open PageResidentMachine (Header Effect Resident)
open PageCollectMachine (Indexed)
open HierarchySeekMachine (Handles Stack frameRow)
open FingerTree.ReadCode.Block (Heap)
open scoped Classical

abbrev Mem := PointerMachine.Store 36 4
abbrev Code := Script 36 4
def handle (names : ℕ→ℕ) : Handles := fun k t => names (self k t).addr

/-- Each ancestor carries the resident and the focus returned by descent. -/
inductive Path : ℕ → Type
  | last {k} (t : RecordKeys.Tree (k+1)) (f : RecordKeys.Page.Focus (RecordKeys.Tree k)) : Path k
  | more {k} (t : RecordKeys.Tree (k+1)) (f : RecordKeys.Page.Focus (RecordKeys.Tree k)) (tail : Path (k+1)) : Path k

def Path.frames {k} : Path k → List HierarchySeekMachine.Frame
  | .last t f => [⟨k,t,f⟩]
  | .more t f rest => ⟨k,t,f⟩::rest.frames

def Path.work {k} : Path k → ℕ
  | .last _ f => 120*f.path.length+90
  | .more _ f tail => 120*f.path.length+90+tail.work

def Path.space {k} : Path k → ℕ
  | .last _ f => 2*f.path.length+2
  | .more _ f tail => 2*f.path.length+2+tail.space

def changed {k} (t : RecordKeys.Tree (k+1)) (f : RecordKeys.Page.Focus (RecordKeys.Tree k))
    (e : RecordKeys.Item (RecordKeys.Tree k)) : RecordKeys.Tree (k+1) :=
  (t.1,⟨t.2.arity,(RecordKeys.Page.close f.path (.tip e)).ret⟩)

def Path.result {k} : Path k → RecordKeys.Item (RecordKeys.Tree k) → (n : ℕ) × RecordKeys.Tree (n+1)
  | .last t f,e => ⟨k,changed t f e⟩
  | .more t f tail,e => tail.result (entry (k+1) (changed t f e))

structure Live (h : Heap 4) (i : ℕ) : Prop where
  get : ∃ hd d,h.lookup i=some hd ∧ Header hd ∧ hd 3=.ptr d

theorem Live.mono {h k i} (l : Live h i) (keep : Kept h k) : Live k i := by
  obtain ⟨r,d,rd,ty,v⟩ := l.get;exact ⟨r,d,keep _ _ rd,ty,v⟩

theorem Live.after {h k i j} (l : Live h i) (eff : Effect h k j) (updated : Live k j) : Live k i := by
  by_cases eq : i=j
  · exact eq ▸ updated
  · obtain ⟨r,d,rd,ty,v⟩ := l.get;exact ⟨r,d,eff.frame _ eq _ rd,ty,v⟩

theorem resident_live {α β : Type} {child : α→ℕ} {parent : β→ℕ} {h n p} (r : PageResidentMachine.Resident child parent h n p) :
    Live h (parent n) := by
  obtain ⟨hd,_,d,rd,ty,_,v,_,_⟩ := r.read;exact ⟨hd,d,rd,ty,v⟩

private theorem frames_after {α : Type} {h k a} {addr : α→ℕ} {w fs} (z : Frames addr h w fs)
    (old : Live h a) (eff : Effect h k a) : Frames addr k w fs := by
  obtain ⟨r,d,old,_,link⟩ := old.get
  induction z with
  | nil => exact .nil
  | @cons i f tail j fs rd sib _ ih =>
    have ne : i≠a := by
      intro eq;subst i;rw [old] at rd;obtain eq := Option.some.inj rd
      have clash := (congrFun eq 3).symm.trans link;cases clash
    exact .cons (eff.frame _ ne _ rd) (eff.refs sib) ih

theorem stack_after {addr : Handles} {h k a w fs} (z : Stack addr h w fs) (old : Live h a) (eff : Effect h k a) :
    Stack addr k w fs := by
  induction z with
  | nil => exact .nil
  | @cons i f fs y w rd zip tail ih =>
    obtain ⟨r,d,read,typed,_⟩ := old.get
    have ne : i≠a := by
      intro eq;subst i;rw [read] at rd;obtain eq := Option.some.inj rd
      obtain ⟨v,pointer⟩ := typed.vertical
      have clash := (congrFun eq 1).symm.trans pointer;cases clash
    exact .cons (eff.frame _ ne _ rd) (frames_after zip old eff) ih

def Ready (s : Mem) (addr : ℕ) (w : Word) :=
  s.reg 0=.ptr addr ∧ s.reg 32=w ∧ s.reg 34=HierarchySeekMachine.flagWord w ∧ s.reg 35=.nil

def mark : Code := .branch (.equal 32 35) (set 34 1) (assign (.clear 34))
def init : Code := .seq (assign (.clear 35)) mark
def args : Code := ops [.read 32 2 16,.assignment (.copy 0 24)]
def collect : Routine 36 4 := .seq 0 (args.code 0) (PageInsertMachine.same.bank 4)
def publish : Routine 36 4 := .seq 0 (HierarchyRepairMachine.popFrame.code 0) (.seq 0 (PageResidentMachine.program.bank 4) (mark.code 0))
def step := Routine.seq 0 collect publish
def loop := Routine.repeatWhile (.equal 34 35) 0 step
def program := Routine.seq 0 (init.code 0) loop

private theorem mark_exec (s : Mem) {w} (ptr : s.reg 32=w) (nil_ : s.reg 35=.nil) :
    mark.exec s=some (s.put 34 (HierarchySeekMachine.flagWord w)) := by
  by_cases eq : w=.nil <;> simp [mark,HierarchySeekMachine.flagWord,Script.exec,Atom.exec,Assignment.eval,
    Comparison.target,Merger.Physical.BridgeCode.set,assign,ptr,nil_,eq]

private theorem step_runs (names : ℕ→ℕ) (s : Mem) (k : ℕ) (t : RecordKeys.Tree (k+1))
    (f : RecordKeys.Page.Focus (RecordKeys.Tree k)) (e : RecordKeys.Item (RecordKeys.Tree k)) {i fs}
    (input : Indexed (handle names k) s.heap (.tip e))
    (stack : Stack (handle names) s.heap (.ptr i) (⟨k,t,f⟩::fs))
    (ready : Ready s (handle names k e.data) (.ptr i)) (slot : Live s.heap (handle names (k+1) t)) :
    let z := changed t f e
    ∃ u w, step.Runs s u (120*f.path.length+80) (s.size+2*f.path.length+2) ∧
      Ready u (handle names (k+1) z) w ∧ Stack (handle names) u.heap w fs ∧
      PageResidentMachine.Resident (handle names k) (handle names (k+1)) u.heap z z.2.dir ∧
      (∀ j,Live s.heap j → Live u.heap j) ∧ u.size=s.size+2*f.path.length+2 := by
  obtain ⟨atChild,head,_,nil_⟩ := ready
  cases stack with | @cons _ _ _ y w read zip tail =>
    let d := f.path.length
    let a := (s.put 16 y).put 24 (.ptr (handle names k e.data))
    have prep : args.exec s=some a := by simp [args,ops,Script.exec,Atom.exec,Assignment.eval,
      Store.put,Function.update,a,head,read,frameRow,row,atChild]
    obtain ⟨b,edit,packed,keep,bs⟩ := PageInsertMachine.replace_runs (handle names k) (a.base (K:=4)) 0 t.2 f e input rfl zip rfl
    let m := b.extend (a.extra (K:=4) (R:=32))
    have er := PageInsertMachine.same.bank_runs (a.extra (K:=4) (R:=32)) edit
    rw [Store.extend_base] at er
    obtain ⟨j,r0,_,ref⟩ := packed
    let old := handle names (k+1) t
    let z := changed t f e
    let v := (m.put 20 (.ptr old)).put 32 w
    have read_ : m.heap.lookup i=some (frameRow old t.2.arity y w) := keep _ _ read
    have pop : HierarchyRepairMachine.popFrame.exec m=some v := by
      simp [HierarchyRepairMachine.popFrame,ops,Script.exec,Atom.exec,Store.put,Function.update,v,
        show m.reg 32=.ptr i from head,read_,frameRow,row]
    obtain ⟨hdr,desc,hit,typed,_⟩ := slot.get
    obtain ⟨c,pub,ret,res,eff,cs,_⟩ := PageResidentMachine.publish_runs (handle names k) (handle names (k+1))
      (v.base (K:=4)) z z.2.dir ref r0 (keep _ _ hit) typed rfl
    let q := c.extend (v.extra (K:=4) (R:=32))
    let u := q.put 34 (HierarchySeekMachine.flagWord w)
    have pr := PageResidentMachine.program.bank_runs (v.extra (K:=4) (R:=32)) pub
    rw [Store.extend_base] at pr
    have mk := mark_exec q (w:=w) rfl nil_
    have tr := Routine.seq_runs 0 (Routine.seq_runs 0 (args.sound 0 prep).1 er)
      (Routine.seq_runs 0 (HierarchyRepairMachine.popFrame.sound 0 pop).1 (Routine.seq_runs 0 pr (mark.sound 0 mk).1))
    have sm : m.size=s.size+2*d := bs
    have sq : q.size=m.size+2 := cs
    exact ⟨u,w,tr.mono (by change 4+1+(120*d+12)+1+(4+1+(42+1+2))≤120*d+80;omega)
      (by change max (max s.size (s.size+2*d)) (max m.size (max (m.size+2) q.size))≤s.size+2*d+2;omega),
      ⟨ret,rfl,rfl,nil_⟩,stack_after (tail.mono keep) (slot.mono keep) eff,res,
      fun j earlier => (earlier.mono keep).after eff (resident_live res),by change q.size=s.size+2*d+2;omega⟩

def Alive (names : ℕ→ℕ) (h : Heap 4) (fs : List HierarchySeekMachine.Frame) :=
  ∀ f∈fs, Live h (handle names (f.height+1) f.tree)

def Result (names : ℕ→ℕ) (s : Mem) (out : (n : ℕ) × RecordKeys.Tree (n+1)) :=
  Ready s (handle names (out.1+1) out.2) .nil ∧
  PageResidentMachine.Resident (handle names out.1) (handle names (out.1+1)) s.heap out.2 out.2.2.dir

private theorem head_present {names : ℕ→ℕ} {h w f fs} (stack : Stack (handle names) h w (f::fs)) :
    ∃ i,w=.ptr i := by cases stack;exact ⟨_,rfl⟩

private theorem loop_runs (names : ℕ→ℕ) (s : Mem) {k} (path : Path k) (e : RecordKeys.Item (RecordKeys.Tree k)) {w}
    (input : Indexed (handle names k) s.heap (.tip e))
    (stack : Stack (handle names) s.heap w path.frames) (live : Alive names s.heap path.frames)
    (ready : Ready s (handle names k e.data) w) :
    ∃ u,loop.Runs s u path.work (s.size+path.space) ∧ Result names u (path.result e) ∧
      u.size=s.size+path.space ∧ ∀j,Live s.heap j → Live u.heap j := by
  induction path generalizing s w with
  | @last k t f =>
    obtain ⟨i,rfl⟩ := head_present stack
    have go : (Comparison.equal 34 35).target s=some true := by
      simp [Comparison.target,ready.2.2.1,ready.2.2.2,HierarchySeekMachine.flagWord]
    obtain ⟨m,next,run,rdy,empty,res,pass,sz⟩ := step_runs names s k t f e input stack ready (live _ List.mem_cons_self)
    cases empty with | nil =>
      have stop : (Comparison.equal 34 35).target m=some false := by
        simp [Comparison.target,rdy.2.2.1,rdy.2.2.2,HierarchySeekMachine.flagWord]
      have r := Routine.while_step go run (Routine.while_done (reg:=0) (body:=step) stop)
      refine ⟨m,r.mono ?_ ?_,⟨rdy,res⟩,?_,pass⟩
      · change 120*f.path.length+80+2+1≤120*f.path.length+90;omega
      · change max (max s.size (s.size+2*f.path.length+2)) (max m.size m.size)≤s.size+(2*f.path.length+2);omega
      · change m.size=s.size+(2*f.path.length+2);omega
  | @more k t f tail ih =>
    obtain ⟨i,rfl⟩ := head_present stack
    have go : (Comparison.equal 34 35).target s=some true := by
      simp [Comparison.target,ready.2.2.1,ready.2.2.2,HierarchySeekMachine.flagWord]
    obtain ⟨m,next,run,rdy,remain,res,pass,sz⟩ := step_runs names s k t f e input stack ready (live _ List.mem_cons_self)
    have rest : Alive names m.heap tail.frames := fun p mem => pass _ (live p (List.mem_cons_of_mem _ mem))
    obtain ⟨u,above,out,us,keep⟩ := ih m (entry (k+1) (changed t f e)) res.indexed remain rest rdy
    have r := Routine.while_step go run above
    refine ⟨u,r.mono ?_ ?_,out,?_,fun j v => keep j (pass j v)⟩
    · change 120*f.path.length+80+2+tail.work≤120*f.path.length+90+tail.work;omega
    · change max (max s.size (s.size+2*f.path.length+2)) (max m.size (m.size+tail.space))≤s.size+(2*f.path.length+2+tail.space);omega
    · change u.size=s.size+(2*f.path.length+2+tail.space);omega

/-- A single uniform pointer machine propagates a replacement through
all saved ancestors. The last write installs the resulting query-ready
root. Time and committed rows sum over the actual interior zippers. -/
theorem replace_runs (names : ℕ→ℕ) (s : Mem) {k} (path : Path k) (e : RecordKeys.Item (RecordKeys.Tree k)) {w}
    (input : Indexed (handle names k) s.heap (.tip e))
    (stack : Stack (handle names) s.heap w path.frames) (live : Alive names s.heap path.frames)
    (payload : s.reg 0=.ptr (handle names k e.data)) (head : s.reg 32=w) :
    ∃ u,program.Runs s u (path.work+6) (s.size+path.space) ∧ Result names u (path.result e) ∧
      u.size=s.size+path.space ∧ ∀j,Live s.heap j → Live u.heap j := by
  let m := (s.put 35 .nil).put 34 (HierarchySeekMachine.flagWord w)
  have ev : init.exec s=some m := by
    have mk := mark_exec (s.put 35 .nil) head rfl
    simpa only [init,Script.exec,assign,Atom.exec,Assignment.eval,Option.bind_some] using mk
  obtain ⟨u,run,out,size,keep⟩ := loop_runs names m path e input stack live ⟨payload,head,rfl,rfl⟩
  have tr := Routine.seq_runs 0 (init.sound 0 ev).1 run
  exact ⟨u,tr.mono (by change 4+1+path.work≤path.work+6;omega) (by change max s.size (s.size+path.space)≤_;omega),
    out,size,keep⟩

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.HierarchyReplaceMachine
