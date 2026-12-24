module

public import DCH.Hull.ChartBucketRoute
import Mathlib.Tactic

/-! Descend the hierarchy with a single read-only pointer loop. Its
instruction count is bounded by the symbolic location clock, including
visits to terminal pages and navigation headers. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Locate
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys
open Merger.Physical.BridgeCode (Script Atom ops assign)
open BucketMemory.Native.Historical (SideAt)
open scoped Classical
local notation "p" => NavigationRoute.port

def loadRoot : Code := .branch (.equal (p 3) (p 4)) .skip (.atom (.read (p 3) 0 (p 3)))
def fall : Code := .seq (ops [.read (p 3) 2 (p 0),.read (p 3) 3 (p 3),.read (p 3) 3 (p 3)]) loadRoot
def mark : Code := .branch (.equal (p 3) (p 4)) (assign (.constant 1 (p 9))) (assign (.clear (p 9)))
def prepare : Code := .seq (ops [.assignment (.clear (p 4)),.assignment (.constant 0 (p 5))])
  (.seq loadRoot mark)
def peek : Code := .atom (.read (p 3) 0 (p 6))
def atTip := Comparison.equal (p 6) (p 4)
def proceed : Program := .branch atTip (fall.code (p 4)) fork
def body : Program := .seq (p 4) (peek.code (p 4)) (.seq (p 4) proceed (mark.code (p 4)))
def check := Comparison.equal (p 9) (p 4)
def loop : Program := Routine.repeatWhile check (p 4) body
def program : Program := .seq (p 4) (prepare.code (p 4)) loop

def Marked (s : Full) (a b v w : Word) :=
  Ready s a b v w ∧ s.reg (p 9)=ResidentCommands.marker w

private theorem load_exec {s : Full} {a b v w i} (ready : Ready s a b v w)
    (start : Begin s.heap w i) :
    ∃t,loadRoot.exec s=some t ∧ t.heap=s.heap ∧ Ready t a b v i := by
  cases start with
  | stop => exact ⟨s,by simp [loadRoot,Script.exec,Comparison.target,ready.cursor_,ready.null],rfl,ready⟩
  | @root j k row read link =>
    refine ⟨s.put (p 3) (.ptr k),?_,rfl,?_⟩
    · simp [loadRoot,Script.exec,Comparison.target,ready.cursor_,ready.null,Atom.exec,read,link]
    · rcases ready with ⟨_,_,_,_,_,_⟩
      constructor <;> simp [Store.put] <;> assumption

private theorem fall_exec {s : Full} {a b v i row child slot key j}
    (ready : Ready s a b v (.ptr i)) (rd : s.heap.lookup i=some row)
    (page : row 2=.ptr child) (ptr : row 3=.ptr slot) (key_ : s.heap.lookup slot=some key)
    (more : Begin s.heap (key 3) j) :
    ∃t,fall.exec s=some t ∧ t.heap=s.heap ∧ Ready t a b (.ptr child) j := by
  let u := (s.put (p 0) (.ptr child)).put (p 3) (key 3)
  have ev : (ops [.read (p 3) 2 (p 0),.read (p 3) 3 (p 3),.read (p 3) 3 (p 3)] : Code).exec s=some u := by
    simp [ops,Script.exec,Atom.exec,u,Store.put,rd,ready.cursor_,page,ptr,key_]
  have args : Ready u a b (.ptr child) (key 3) := by
    rcases ready with ⟨_,_,_,_,_,_⟩
    constructor <;> simp [u,Store.put] <;> assumption
  obtain ⟨t,run,heap,res⟩ := load_exec args more
  exact ⟨t,by rw [fall,Script.exec,ev];exact run,heap,res⟩

private theorem mark_exec {s : Full} {a b v w} (ready : Ready s a b v w) :
    ∃t,mark.exec s=some t ∧ t.heap=s.heap ∧ Marked t a b v w := by
  refine ⟨s.put (p 9) (ResidentCommands.marker w),?_,rfl,ready.same ?_,by simp [Store.put]⟩
  · by_cases eq : w=.nil <;>
      simp [mark,Script.exec,Atom.exec,Comparison.target,Assignment.eval,assign,ready.cursor_,ready.null,eq,
        ResidentCommands.marker]
  · intro j hj
    have ne : j≠9 := by intro he;subst j;contradiction
    simp [Store.put,ne]

private theorem begin_runs {s : Full} {a b v w i} (lo : s.reg (p 1)=a)
    (hi : s.reg (p 2)=b) (page : s.reg (p 0)=v) (side : s.reg (p 3)=w)
    (start : Begin s.heap w i) :
    ∃t,(prepare.code (p 4)).Runs s t 10 s.size ∧ t.heap=s.heap ∧ Marked t a b v i := by
  let u := (s.put (p 4) .nil).put (p 5) (.scalar 0)
  have ready : Ready u a b v w := by constructor <;> simp [u,Store.put] <;> assumption
  obtain ⟨m,ev,h1,args⟩ := load_exec ready start
  obtain ⟨t,done,h2,out⟩ := mark_exec args
  have init : (ops [.assignment (.clear (p 4)),.assignment (.constant 0 (p 5))] : Code).exec s=some u := by rfl
  have run : prepare.exec s=some t := by simp only [prepare,Script.exec,init,Option.bind_some,ev,done]
  exact ⟨t,(prepare.sound (p 4) run).1,h2.trans h1,out⟩

private theorem peek_exec {s : Full} {a b v i row} (ready : Ready s a b v (.ptr i))
    (rd : s.heap.lookup i=some row) :
    ∃t,(peek.code (p 4)).Runs s t 1 s.size ∧ t.heap=s.heap ∧ Ready t a b v (.ptr i) ∧ t.reg (p 6)=row 0 := by
  let t := s.put (p 6) (row 0)
  have ev : peek.exec s=some t := by simp [peek,Script.exec,Atom.exec,ready.cursor_,rd,t]
  refine ⟨t,(peek.sound (p 4) ev).1,rfl,ready.same ?_,by simp [t,Store.put]⟩
  intro j hj
  have ne : j≠6 := by intro he;subst j;contradiction
  simp [t,Store.put,ne]

private theorem joined {s u v : Full} {a b x y} {N : ℕ}
    (read : (peek.code (p 4)).Runs s u 1 s.size)
    (go : proceed.Runs u v (2*N+20) u.size)
    (hu : u.heap=s.heap) (hv : v.heap=u.heap) (next : Ready v a b x y) :
    ∃t,body.Runs s t (2*N+25) s.size ∧ t.heap=s.heap ∧ Marked t a b x y := by
  obtain ⟨t,ev,ht,ok⟩ := mark_exec next
  have joined_ := Routine.seq_runs (p 4) read (Routine.seq_runs (p 4) go (mark.sound (p 4) ev).1)
  have first : u.size=s.size := congrArg (fun h => h.keys.card) hu
  have second : v.size=u.size := congrArg (fun h => h.keys.card) hv
  exact ⟨_,joined_.mono (by change 1+1+(_+1+2)≤_;omega) (by omega),ht.trans (hv.trans hu),ok⟩

private theorem continue_ {s t u : Full} {a b v i w} {N n : ℕ}
    (init : Marked s a b v (.ptr i)) (step : body.Runs s t (2*N+25) s.size)
    (heap : t.heap=s.heap)
    (tail : loop.Runs t u ((2*N+27)*n+1) t.size) (out : Marked u a b w .nil) (last : u.heap=t.heap) :
    ∃z,loop.Runs s z ((2*N+27)*(n+1)+1) s.size ∧ z.heap=s.heap ∧ Marked z a b w .nil := by
  have yes : check.target s=some true := by simp [check,Comparison.target,init.2,init.1.null,ResidentCommands.marker]
  have run := Routine.while_step yes step tail
  have size : t.size=s.size := congrArg (fun h => h.keys.card) heap
  exact ⟨u,run.mono (by rw [Nat.mul_add,Nat.mul_one];omega) (by omega),last.trans heap,out⟩

theorem loop_runs {h fb tag lo hi v start out n} {x y N}
    (limit : NavigationCompare.clock≤N) (good : fb.Valid tag)
    (low : SideAt fb tag h x (.key lo)) (high : SideAt fb tag h y (.key hi))
    (path : Path h fb tag lo hi v start out n) (s : Full) (heap : s.heap=h)
    (init : Marked s (.ptr x) (.ptr y) v start) :
    ∃t,loop.Runs s t ((2*N+27)*n+1) s.size ∧ t.heap=s.heap ∧ Marked t (.ptr x) (.ptr y) out .nil := by
  induction path generalizing s with
  | stop =>
    have no : check.target s=some false := by simp [check,Comparison.target,init.2,init.1.null,ResidentCommands.marker]
    exact ⟨s,by simpa [loop] using (Routine.while_done (reg:=p 4) (body:=body) no),rfl,init⟩
  | leaf read end_ page ptr key_ more _ ih =>
    obtain ⟨u,peek_,mem,args,cut⟩ := peek_exec init.1 (heap ▸ read)
    have test : atTip.target u=some true := by simp [atTip,Comparison.target,args.null,cut,end_]
    have base := mem.trans heap
    obtain ⟨v,ev,mem',next⟩ := fall_exec args (base ▸ read) page ptr (base ▸ key_) (base ▸ more)
    have go := Routine.branch_runs (Q:=fork) test (fall.sound (p 4) ev).1
    obtain ⟨t,step,keep,ready⟩ := joined (N:=N) peek_
      (go.mono (by change 9+1≤_;omega) (max_self _).le) mem mem' next
    obtain ⟨z,tail,last,out⟩ := ih t (keep.trans heap) ready
    exact continue_ init step keep tail out last
  | fork read mid left right cut _ ih =>
    obtain ⟨u,peek_,mem,args,key⟩ := peek_exec init.1 (heap ▸ read)
    have test : atTip.target u=some false := by simp [atTip,Comparison.target,args.null,key,mid]
    have base := mem.trans heap
    obtain ⟨v,go,mem',next⟩ := fork_runs limit good args (base ▸ read) left right (key.trans mid)
      (base ▸ low) (base ▸ high) (base ▸ cut)
    have move := Routine.branch_runs (P:=fall.code (p 4)) test go
    obtain ⟨t,step,keep,ready⟩ := joined (N:=N) peek_ (move.mono le_rfl (max_self _).le) mem mem' next
    obtain ⟨z,tail,last,out⟩ := ih t (keep.trans heap) ready
    exact continue_ init step keep tail out last
  | mono _ le ih =>
    obtain ⟨t,run,kept,out⟩ := ih s heap init
    exact ⟨t,run.mono (Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _) le_rfl,kept,out⟩

theorem program_runs {fb tag lo hi v w start out n} {x y N} (s : Full)
    (limit : NavigationCompare.clock≤N) (good : fb.Valid tag)
    (low : SideAt fb tag s.heap x (.key lo)) (high : SideAt fb tag s.heap y (.key hi))
    (begin_ : Begin s.heap w start) (path : Path s.heap fb tag lo hi v start out n)
    (lo_ : s.reg (p 1)=.ptr x) (hi_ : s.reg (p 2)=.ptr y) (page : s.reg (p 0)=v) (side : s.reg (p 3)=w) :
    ∃t,program.Runs s t ((2*N+27)*n+12) s.size ∧ t.heap=s.heap ∧ t.reg (p 0)=out := by
  obtain ⟨m,ev,heap,args⟩ := begin_runs lo_ hi_ page side begin_
  obtain ⟨t,run,keep,done⟩ := loop_runs limit good low high path m heap args
  have size : m.size=s.size := congrArg (fun h => h.keys.card) heap
  exact ⟨_,(Routine.seq_runs (p 4) ev run).mono (by omega) (by omega),keep.trans heap,done.1.page_⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Locate
