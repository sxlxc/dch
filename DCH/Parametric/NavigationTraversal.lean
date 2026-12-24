module

public import DCH.Parametric.NavigationBuildMachine
import Mathlib.Tactic

/-! Uniform postorder reconstruction of a searchable update directory.
The input is the ordinary physical query directory and its real
residents' extent sidecars. -/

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

abbrev Mem := PointerMachine.Store 40 4
abbrev Code := Script 40 4

def stackRow (v w : Word) := row v w .nil .nil
def fields : Fin 4→Fin 16 := ![3,4,5,5]
def pushArgs (x d : Fin 40) : Code := ops [.assignment (.copy x 3),.assignment (.copy d 4),.assignment (.clear 5)]
def pushRet (d : Fin 40) : Code := assign (.copy 11 d)
def push (x d : Fin 40) : Routine 40 4 := .seq 0 ((pushArgs x d).code 0)
  (.seq 0 ((MakeRecord.make 11 fields).bank 24) ((pushRet d).code 0))

private theorem push_runs (s : Mem) (x d : Fin 40) (hi : 32≤d.val) :
    ∃ u i,(push x d).Runs s u 20 (s.size+1) ∧ u.reg d=.ptr i ∧
      u.heap.lookup i=some (stackRow (s.reg x) (s.reg d)) ∧ Kept s.heap u.heap ∧
      u.size=s.size+1 ∧ ∀j : Fin 40,32≤j.val → j≠d → u.reg j=s.reg j := by
  let t := ((s.put 3 (s.reg x)).put 4 (s.reg d)).put 5 .nil
  have ne : d≠3 := by intro eq;subst d;contradiction
  have ev : (pushArgs x d).exec s=some t := by simp [pushArgs,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,Function.update_of_ne ne,t]
  let m := MakeRecord.made (t.base (K:=24)) 11 fields
  let b := m.extend (t.extra (R:=16) (K:=24))
  let i := QueryPageMachine.fresh s.heap
  let u := b.put d (.ptr i)
  have go := (MakeRecord.make 11 fields).bank_runs (t.extra (R:=16) (K:=24)) (MakeRecord.make_runs (t.base (K:=24)) 11 fields (by decide))
  rw [Store.extend_base] at go
  have done_ : (pushRet d).exec b=some u := rfl
  have cell : (t.base (K:=24)).reg ∘ fields=stackRow (s.reg x) (s.reg d) := by funext j;fin_cases j <;> rfl
  have bh : b.heap=s.heap.insert i (stackRow (s.reg x) (s.reg d)) := congrArg (s.heap.insert i) cell
  have sz : b.size=s.size+1 := (QueryPageMachine.insert_fresh s.heap ((t.base (K:=24)).reg ∘ fields)).2
  have run := Routine.seq_runs 0 ((pushArgs x d).sound 0 ev).1 (Routine.seq_runs 0 go ((pushRet d).sound 0 done_).1)
  refine ⟨u,i,run.mono (by change 6+1+(10+1+1)≤20;decide) (by change max s.size (max (s.size+1) b.size)≤_;omega),
    Function.update_self ..,bh ▸ Finmap.lookup_insert _,bh ▸ (QueryPageMachine.insert_fresh ..).1,sz,?_⟩
  intro j hj diff
  have big : 16≤j.val := by omega
  have eq : Fin.natAdd 16 (⟨j.val-16,by have := j.isLt;omega⟩ : Fin 24)=j := Fin.ext (by simp;omega)
  have dj (a : Fin 40) (bound : a.val≤5) : j≠a := by intro e;subst a;omega
  change Function.update b.reg d (.ptr i) j=s.reg j
  rw [Function.update_of_ne diff]
  have kept (q : Fin 24) : b.reg (Fin.natAdd 16 q)=t.reg (Fin.natAdd 16 q) := by simp [b,Store.extend,Store.extra]
  have hit := kept (⟨j.val-16,by have := j.isLt;omega⟩ : Fin 24)
  rw [eq] at hit
  rw [hit];simp only [t,Store.put,Function.update_of_ne (dj 5 (by decide)),
    Function.update_of_ne (dj 4 (by decide)),Function.update_of_ne (dj 3 (by decide))]

/-- Directory forks constructed by the record hierarchy contain the
actual adjoining extrema of their children. -/
inductive Canonical {α : Type} : RecordKeys.Page α → Prop
  | tip (e : RecordKeys.Item α) : Canonical (.tip e)
  | link {l r} (left : Canonical l) (right : Canonical r) : Canonical (RecordKeys.Page.link l r)

theorem Canonical.parts {α : Type} {l r : RecordKeys.Page α} (c : Canonical (RecordKeys.Page.link l r)) :
    Canonical l ∧ Canonical r := by
  generalize he : RecordKeys.Page.link l r=p at c
  cases c with
  | tip e => cases he
  | @link a b ca cb =>
    injection he with _ _ _ _ hl hr
    exact ⟨hl ▸ ca,hr ▸ cb⟩

inductive Jobs {α : Type} (addr slot : α→ℕ) (fb : Row) (tag : Point→ℕ) (h : Heap 4) :
    Word → List (Option (RecordKeys.Page α)) → Prop
  | nil : Jobs addr slot fb tag h .nil []
  | visit {p n i w ps} (row_ : h.lookup i=some (stackRow (.ptr n) w))
      (page : Stored (fun c => addr c.data) h (directory p) n) (canonical : Canonical p)
      (bounds : ∀e∈items p, NavigationBuildMachine.Bounds addr slot fb tag h e)
      (tail : Jobs addr slot fb tag h w ps) : Jobs addr slot fb tag h (.ptr i) (some p::ps)
  | join {i w ps} (row_ : h.lookup i=some (stackRow .nil w)) (tail : Jobs addr slot fb tag h w ps) :
      Jobs addr slot fb tag h (.ptr i) (none::ps)

theorem Jobs.mono {α : Type} {addr slot : α→ℕ} {fb tag h k w ps} (s : Jobs addr slot fb tag h w ps) (keep : Kept h k) :
    Jobs addr slot fb tag k w ps := by
  induction s with
  | nil => exact .nil
  | visit read page canon ix _ ih => exact .visit (keep _ _ read) (page.mono keep) canon (fun e hit => (ix e hit).mono keep) ih
  | join read _ ih => exact .join (keep _ _ read) ih

inductive Results {α : Type} (addr slot : α→ℕ) (fb : Row) (tag : Point→ℕ) (h : Heap 4) :
    Word → List (RecordKeys.Page α) → Prop
  | nil : Results addr slot fb tag h .nil []
  | cons {i a p w ps} (row_ : h.lookup i=some (stackRow (.ptr a) w)) (pushed : Wrapped addr slot fb tag h p a)
      (tail : Results addr slot fb tag h w ps) : Results addr slot fb tag h (.ptr i) (p::ps)

theorem Results.mono {α : Type} {addr slot : α→ℕ} {fb tag h k w ps} (s : Results addr slot fb tag h w ps) (keep : Kept h k) :
    Results addr slot fb tag k w ps := by
  induction s with
  | nil => exact .nil
  | cons read built _ ih => exact .cons (keep _ _ read) (built.mono keep) ih

def takeJob : Code := ops [.read 32 0 0,.read 32 1 32]
def readKey : Code := load 0 0 2
def readChild : Code := load 0 2 0
def children : Code := ops [.read 0 2 36,.read 0 3 37]
def popTwo : Code := ops [.read 33 0 1,.read 33 1 33,.read 33 0 0,.read 33 1 33]
def combine := Routine.seq 0 (popTwo.code 0) (.seq 0 (NavigationBuildMachine.join.bank 8) (push 0 33))
def leaf := Routine.seq 0 (readChild.code 0) (.seq 0 (NavigationBuildMachine.terminal.bank 8) (push 0 33))
def fork := Routine.seq 0 (children.code 0) (.seq 0 (push 35 32) (.seq 0 (push 37 32) (push 36 32)))
def visit := Routine.seq 0 (readKey.code 0) (.branch (.equal 2 35) leaf fork)
def dispatch := Routine.seq 0 (takeJob.code 0) (.branch (.equal 0 35) combine visit)
def flag : Code := .branch (.equal 32 35) (set 34 1) (assign (.clear 34))
def body := Routine.seq 0 dispatch (flag.code 0)
def loop := Routine.repeatWhile (.equal 34 35) 0 body
def ready (s : Mem) (w v : Word) := s.reg 32=w ∧ s.reg 33=v ∧ s.reg 35=.nil
def marked (s : Mem) (w v : Word) := ready s w v ∧ s.reg 34=HierarchySeekMachine.flagWord w

private theorem flag_exec (s : Mem) {w v} (rep : ready s w v) :
    flag.exec s=some (s.put 34 (HierarchySeekMachine.flagWord w)) := by
  by_cases empty : w=.nil <;> simp [flag,HierarchySeekMachine.flagWord,Script.exec,Atom.exec,Assignment.eval,
    Comparison.target,Merger.Physical.BridgeCode.set,assign,rep.1,rep.2.2,empty]

private theorem take_exec (s : Mem) {i x w} (at_ : s.reg 32=.ptr i) (hit : s.heap.lookup i=some (stackRow x w)) :
    takeJob.exec s=some ((s.put 0 x).put 32 w) := by
  simp [takeJob,ops,Script.exec,Atom.exec,Store.put,Function.update,at_,hit,stackRow,row]

inductive Move {α : Type} : List (Option (RecordKeys.Page α)) → List (RecordKeys.Page α) →
    List (Option (RecordKeys.Page α)) → List (RecordKeys.Page α) → Prop
  | leaf (e) (tasks values) : Move (some (.tip e)::tasks) values tasks (.tip e::values)
  | fork (l r) (tasks values) : Move (some (RecordKeys.Page.link l r)::tasks) values
      (some l::some r::none::tasks) values
  | join (l r) (tasks values) : Move (none::tasks) (r::l::values) tasks (RecordKeys.Page.link l r::values)

private theorem move_runs {α : Type} (addr slot : α→ℕ) (fb : Row) (tag : Point→ℕ) (s : Mem) {w v ts vs ts' vs'}
    (jobs : Jobs addr slot fb tag s.heap w ts) (results : Results addr slot fb tag s.heap v vs) (regs : ready s w v)
    (do_ : Move ts vs ts' vs') :
    ∃ u w' v',dispatch.Runs s u 230 (s.size+6) ∧ ready u w' v' ∧ Jobs addr slot fb tag u.heap w' ts' ∧
      Results addr slot fb tag u.heap v' vs' ∧ Kept s.heap u.heap ∧ u.size≤s.size+6 := by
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
        have ds : d.size=s.size+2 := sz
        have size : u.size=d.size+1 := us
        have stay : Kept s.heap u.heap := fun i r h => back _ _ (keep i r h)
        have head : d.reg 0=.ptr n := ptr
        have result : d.reg 33=v := regs.2.1
        rw [head,result] at row_
        refine ⟨u,w,.ptr j,run.mono (by decide) ?_,⟨(pass 32 (by decide) (by decide)).trans rfl,at_,
          (pass 35 (by decide) (by decide)).trans regs.2.2⟩,tail.mono stay,
          .cons row_ (built.mono back) (results.mono stay),stay,by omega⟩
        change max s.size (max s.size (max s.size (max s.size (max s.size (max (s.size+2) (d.size+1))))))≤s.size+6;omega
  | join l r tasks values =>
    cases jobs with | @join i w _ rd tail =>
      cases results with | @cons j nr _ rest _ hr right rs =>
        cases rs with | @cons j' nl _ bot _ hl left botReps =>
          let a := (s.put 0 .nil).put 32 w
          let b := (((a.put 1 (.ptr nr)).put 33 (.ptr j')).put 0 (.ptr nl)).put 33 bot
          have enter := takeJob.sound 0 (take_exec s regs.1 rd)
          have arg : popTwo.exec a=some b := by
            simp [popTwo,ops,Script.exec,Atom.exec,Store.put,Function.update,a,b,regs.2.1,hr,hl,stackRow,row]
          obtain ⟨m,n,combine_,ptr,built,keep,sz⟩ := NavigationBuildMachine.join_runs addr slot (b.base (K:=8)) l r left right rfl rfl
          let c := m.extend (b.extra (K:=8) (R:=32))
          have call := NavigationBuildMachine.join.bank_runs (b.extra (K:=8) (R:=32)) combine_
          rw [Store.extend_base] at call
          obtain ⟨u,j,push_,at_,row_,back,us,pass⟩ := push_runs c 0 33 (by decide)
          have todo : (Comparison.equal 0 35).target a=some true := by simp [Comparison.target,
            show a.reg 0=.nil from rfl,show a.reg 35=.nil from regs.2.2]
          have run := Routine.seq_runs 0 enter.1 (Routine.branch_runs (Q:=visit) todo
            (Routine.seq_runs 0 (popTwo.sound 0 arg).1 (Routine.seq_runs 0 call push_)))
          have cs : c.size=s.size+5 := sz
          have size : u.size=c.size+1 := us
          have stay : Kept s.heap u.heap := fun i r h => back _ _ (keep i r h)
          have head : c.reg 0=.ptr n := ptr
          have result : c.reg 33=bot := rfl
          rw [head,result] at row_
          refine ⟨u,w,.ptr j,run.mono (by decide) ?_,⟨(pass 32 (by decide) (by decide)).trans rfl,at_,
            (pass 35 (by decide) (by decide)).trans regs.2.2⟩,tail.mono stay,
            .cons row_ (built.mono back) (botReps.mono stay),stay,by omega⟩
          change max s.size (max s.size (max s.size (max (s.size+5) (c.size+1))))≤s.size+6;omega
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
          have ds : d.size=s.size+1 := dz
          have ms : m.size=d.size+1 := mz
          have us : u.size=m.size+1 := uz
          have stay : Kept s.heap u.heap := fun i r hit => ku _ _ (kq _ _ (kj i r hit))
          have r37 : d.reg 37=.ptr pr := (jpass 37 (by decide) (by decide)).trans rfl
          have r36 : m.reg 36=.ptr pl := (qpass 36 (by decide) (by decide)).trans ((jpass 36 (by decide) (by decide)).trans rfl)
          have nil_ : c.reg 35=.nil := regs.2.2
          have tail_ : c.reg 32=w := rfl
          rw [nil_,tail_] at jr;rw [r37,hj] at qr;rw [r36,hq] at zr
          have rest : Jobs addr slot fb tag u.heap (.ptr j) (none::_) := .join (ku _ _ (kq _ _ jr)) (tail.mono stay)
          have save (a : Fin 40) (hi : 32≤a.val) (diff : a≠32) : u.reg a=c.reg a :=
            (pass a hi diff).trans ((qpass a hi diff).trans (jpass a hi diff))
          refine ⟨u,.ptr z,v,run.mono (by decide) ?_,⟨hz,(save 33 (by decide) (by decide)).trans regs.2.1,
            (save 35 (by decide) (by decide)).trans nil_⟩,.visit zr (left.mono stay) lc
              (fun e hit => (bounds e (List.mem_append_left _ hit)).mono stay) (.visit (ku _ _ qr) (right.mono stay) rc
              (fun e hit => (bounds e (List.mem_append_right _ hit)).mono stay) rest),results.mono stay,stay,by omega⟩
          change max s.size (max s.size (max s.size (max s.size (max s.size (max (s.size+1) (max (d.size+1) (m.size+1)))))))≤s.size+6;omega

inductive Schedule {α : Type} : List (Option (RecordKeys.Page α)) → List (RecordKeys.Page α) →
    ℕ → List (RecordKeys.Page α) → Prop
  | done (values) : Schedule [] values 0 values
  | step {ts vs ts' vs' n out} (op : Move ts vs ts' vs') (tail : Schedule ts' vs' n out) :
      Schedule ts vs (n+1) out

def count {α : Type} : RecordKeys.Page α → ℕ
  | .tip _ => 1
  | .fork _ _ _ _ l r => count l+count r+2

private theorem schedule {α : Type} {p : RecordKeys.Page α} (c : Canonical p)
    (ts : List (Option (RecordKeys.Page α))) (vs : List (RecordKeys.Page α)) {n out}
    (tail : Schedule ts (p::vs) n out) : Schedule (some p::ts) vs (count p+n) out := by
  induction c generalizing ts vs n with
  | tip e =>
    rw [show count (.tip e)+n=n+1 by change 1+n=n+1;omega];exact .step (.leaf e ts vs) tail
  | @link l r _ _ il ir =>
    have after_ := Schedule.step (Move.join l r ts vs) tail
    have last_ := ir (none::ts) (l::vs) after_
    have first_ := il (some r::none::ts) vs last_
    have go := Schedule.step (Move.fork l r ts vs) first_
    convert go using 1;change count l+count r+2+n=_;omega

private theorem nonempty {α : Type} {ts vs ts' vs' : _} (op : @Move α ts vs ts' vs') : ts≠[] := by cases op <;> simp

private theorem jobs_ptr {α : Type} {addr slot : α→ℕ} {fb tag h w ts} (st : Jobs addr slot fb tag h w ts)
    (ne : ts≠[]) : w≠.nil := by cases st <;> simp_all

private theorem loop_runs {α : Type} (addr slot : α→ℕ) (fb : Row) (tag : Point→ℕ) (s : Mem) {w v ts vs n out}
    (jobs : Jobs addr slot fb tag s.heap w ts) (results : Results addr slot fb tag s.heap v vs) (regs : marked s w v)
    (plan : Schedule ts vs n out) :
    ∃ u a,loop.Runs s u (236*n+1) (s.size+6*n) ∧ marked u .nil a ∧ Results addr slot fb tag u.heap a out ∧
      Kept s.heap u.heap ∧ u.size≤s.size+6*n := by
  induction plan generalizing s w v with
  | done =>
    cases jobs with | nil =>
      have stop : (Comparison.equal 34 35).target s=some false := by
        simp [Comparison.target,regs.2,regs.1.2.2,HierarchySeekMachine.flagWord]
      exact ⟨s,v,(Routine.while_done (reg:=0) (body:=body) stop).mono (by decide) (by simp),
        regs,results,fun _ _ hit => hit,by simp⟩
  | @step ts vs ts' vs' n out op _ ih =>
    have ne := jobs_ptr jobs (nonempty op)
    have proceed : (Comparison.equal 34 35).target s=some true := by simp [Comparison.target,regs.2,regs.1.2.2,HierarchySeekMachine.flagWord,ne]
    obtain ⟨m,w',v',run,rep,todo,r,mk,sz⟩ := move_runs addr slot fb tag s jobs results regs.1 op
    let a := m.put 34 (HierarchySeekMachine.flagWord w')
    have fl := flag.sound 0 (flag_exec m rep)
    have next : marked a w' v' := ⟨⟨rep.1,rep.2.1,rep.2.2⟩,rfl⟩
    obtain ⟨u,i,rest,ready_,result,uk,us⟩ := ih a todo r next
    have full := Routine.while_step proceed (Routine.seq_runs 0 run fl.1) rest
    have size : a.size≤s.size+6 := sz
    refine ⟨u,i,full.mono ?_ ?_,ready_,result,fun i r hit => uk _ _ (mk i r hit),?_⟩
    · change 230+1+2+2+(236*n+1)≤236*(n+1)+1;omega
    · change max (max s.size (max (s.size+6) m.size)) (max a.size (a.size+6*n))≤s.size+6*(n+1);omega
    · omega

def clear_ : Code := ops [.assignment (.clear 32),.assignment (.clear 33),.assignment (.clear 34),.assignment (.clear 35)]
def finish : Code := load 33 0 0
def rebuild := Routine.seq 0 (clear_.code 0) (.seq 0 (push 0 32) (.seq 0 loop (finish.code 0)))

/-- Rebuild the whole historical comparison directory from a physical
query root. The same program accepts every canonical binary page shape.
Its clock and peak allocations are linear in the number of visited
terminals and forks. -/
theorem rebuild_runs {α : Type} (addr slot : α→ℕ) (s : Mem) (p : RecordKeys.Page α) {fb tag root}
    (stored : Stored (fun c => addr c.data) s.heap (directory p) root) (ptr : s.reg 0=.ptr root)
    (canonical : Canonical p) (bounds : ∀ e∈items p,NavigationBuildMachine.Bounds addr slot fb tag s.heap e) :
    ∃ u i,rebuild.Runs s u (236*count p+34) (s.size+1+6*count p) ∧ u.reg 0=.ptr i ∧ Wrapped addr slot fb tag u.heap p i ∧
      Kept s.heap u.heap ∧ u.size≤s.size+1+6*count p := by
  let a := (((s.put 32 .nil).put 33 .nil).put 34 .nil).put 35 .nil
  have init : clear_.exec s=some a := rfl
  obtain ⟨m,j,make,head,cell,keep,size,high⟩ := push_runs a 0 32 (by decide)
  have row_ : m.heap.lookup j=some (stackRow (.ptr root) .nil) := by
    change m.heap.lookup j=some (stackRow (s.reg 0) .nil) at cell;simpa only [ptr] using cell
  have jobs : Jobs addr slot fb tag m.heap (.ptr j) [some p] :=
    .visit row_ (stored.mono keep) canonical (fun e hit => (bounds e hit).mono keep) .nil
  have regs : marked m (.ptr j) .nil := ⟨⟨head,high 33 (by decide) (by decide),high 35 (by decide) (by decide)⟩,
    (high 34 (by decide) (by decide)).trans (by simp [a,HierarchySeekMachine.flagWord,Store.put,Function.update])⟩
  have plan : Schedule [some p] [] (count p) [p] := by simpa using schedule canonical [] [] (Schedule.done [p])
  obtain ⟨v,w,run,done_,res,back,sz⟩ := loop_runs addr slot fb tag m jobs .nil regs plan
  cases res with | @cons h i _ _ _ rd wrapped tail =>
    let u := v.put 0 (.ptr i)
    have get : finish.exec v=some u := by simp [finish,load,Script.exec,Atom.exec,u,done_.1.2.1,rd,stackRow,row]
    have tr := Routine.seq_runs 0 (clear_.sound 0 init).1 (Routine.seq_runs 0 make (Routine.seq_runs 0 run (finish.sound 0 get).1))
    have ms : m.size=s.size+1 := size
    exact ⟨u,i,tr.mono (by change 8+1+(20+1+(236*count p+1+1+1))≤_;omega)
      (by change max s.size (max (s.size+1) (max (m.size+6*count p) v.size))≤_;omega),rfl,wrapped,
      fun i r hit => back _ _ (keep i r hit),by change v.size≤s.size+1+6*count p;omega⟩

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationTraversal
