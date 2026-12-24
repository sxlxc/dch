module

public import DCH.Hull.ChartBucketEditor
public import DCH.IntervalTree.SymbolicTransaction
import Mathlib.Tactic

/-! Physical argument list for a publication. A line record holds its
successor, descriptor, activity limits and a pointer to the chunk's
shared destination and two endpoints. A retirement uses three null
words for the shared arguments. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Batch
open PointerMachine HeapFrame IntervalTree Parametric
open IntervalTree.Sentinels.Symbolic.RecordKeys (Row Key Placement)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open scoped Classical

abbrev Edits := List IntervalTree.Sentinels.Symbolic.Edit
abbrev Mem := Store (Write.R+5+3) 6
abbrev Code := Script (Write.R+5+3) 6
abbrev Prog := Routine (Write.R+5+3) 6
abbrev Cell := Fin 6→Word
abbrev Extras := Registry.Native.Extra

def atExtra (c : Config) (e : Extras) := {c with extra := e}

def ValidArgs (c : Config) (q : Rows 6) (fb : Row) (row chunk : Cell) : Request → Prop
  | none => chunk 0=.nil ∧ chunk 1=.nil ∧ chunk 2=.nil
  | some v =>
    let z := Placement.named c.tag v.placement
    c.active z.node ∧ chunk 0=.ptr (c.registry.nodes.address (.head z.node)) ∧
      PairAt q fb c.tag (row 2) (row 3) z.lo z.hi ∧
      PairAt q fb c.tag (chunk 1) (chunk 2) (Key.named c.tag v.chunk.1) (Key.named c.tag v.chunk.2)

def Cells (c : Config) (q : Rows 6) (fb : Row) : Word → Edits → Prop
  | w,[] => w=.nil
  | w,(i,d)::xs => ∃a b row chunk,w=.ptr a ∧ q.lookup a=some row ∧ row 4=.ptr b ∧ q.lookup b=some chunk ∧
    c.line i ∧ row 1=.ptr (c.registry.nodes.address (.line i)) ∧ ValidArgs c q fb row chunk d ∧
    Cells c q fb (row 0) xs

def callee (j : Fin (Write.R+5)) := Fin.castAdd 3 j
def pin (i : Fin 47) := callee (Write.arg i)
def pair (i : Fin 5) := callee (Write.aux i)
def upper (i : Fin 3) := Fin.natAdd (Write.R+5) i

@[simp] theorem ne_upper (i j) : callee i≠upper j := by
  intro eq
  have h := congrArg Fin.val eq
  change i.val=Write.R+5+j.val at h
  exact Nat.ne_of_lt (Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)) h
@[simp] theorem upper_ne (i j) : upper i≠callee j := Ne.symm (ne_upper j i)
@[simp] theorem callee_inj {i j} : callee i=callee j ↔ i=j := by simp [callee]
@[simp] theorem upper_inj {i j} : upper i=upper j ↔ i=j := by simp [upper]
@[simp] theorem high (v : Write.Mem) (a : Fin 3→Word) (i : Fin 3) :
    (v.extend a).reg (upper i)=a i := by simp [Store.extend,upper]

def fetch : Code := ops [.read (upper 0) 1 (pin 0),.read (upper 0) 2 (pin 2),
  .read (upper 0) 3 (pin 3),.read (upper 0) 4 (pin 1),.read (pin 1) 1 (pair 3),
  .read (pin 1) 2 (pair 4),.read (pin 1) 0 (pin 1),.read (upper 0) 0 (upper 0)]

def fetched (s : Mem) (row chunk : Cell) :=
  ((((((s.put (pin 0) (row 1)).put (pin 2) (row 2)).put (pin 3) (row 3)).put
    (pair 3) (chunk 1)).put (pair 4) (chunk 2)).put (pin 1) (chunk 0)).put (upper 0) (row 0)

theorem fetch_exec {s : Mem} {a b : ℕ} {row chunk : Cell} (cursor : s.reg (upper 0)=.ptr a)
    (rd : s.heap.lookup a=some row) (ptr : row 4=.ptr b) (more : s.heap.lookup b=some chunk) :
    fetch.exec s=some (fetched s row chunk) := by
  simp [fetch,fetched,ops,Script.exec,Atom.exec,Store.put,cursor,rd,ptr,more,pin,pair,
    Function.update_comm (show callee (Write.arg 1)≠callee (Write.aux 3) by simp),
    Function.update_comm (show callee (Write.arg 1)≠callee (Write.aux 4) by simp)]

def call (s : Mem) := s.base (K:=3)

theorem valid_fetched (s : Mem) (c : Config) (e : Extras) {q fb row chunk i d}
    (ptr : row 1=.ptr (c.registry.nodes.address (.line i)))
    (ok : ValidArgs c q fb row chunk d) :
    let v := call (fetched s row chunk)
    v.reg (Write.arg 0)=.ptr (c.registry.nodes.address (.line i)) ∧
      Write.Handles (atExtra c e) q fb v d := by
  have slots (s : Mem) (j) : (call s).reg j=s.reg (callee j) := rfl
  cases d <;> simpa [ValidArgs,Write.Handles,Config.active,atExtra,slots,fetched,Store.put,pin,pair,ptr] using ok

def mark : Code := .branch (.equal (upper 0) (upper 2))
  (assign (.constant 1 (upper 1))) (assign (.clear (upper 1)))
def init : Code := .seq (assign (.clear (upper 2))) mark
def more := Comparison.equal (upper 1) (upper 2)
def body : Prog := .seq (upper 2) (fetch.code (upper 2))
  (.seq (upper 2) (Write.program.bank 3) (mark.code (upper 2)))
def loop : Prog := Routine.repeatWhile more (upper 2) body
def program : Prog := .seq (upper 2) (init.code (upper 2)) loop

def Ready (s : Mem) (p : Word) := s.reg (upper 0)=p ∧ s.reg (upper 2)=.nil ∧
  s.reg (upper 1)=ResidentCommands.marker p

def marked (s : Mem) := s.put (upper 1) (ResidentCommands.marker (s.reg (upper 0)))

private theorem mark_exec (s : Mem) (zero : s.reg (upper 2)=.nil) :
    mark.exec s=some (marked s) := by
  by_cases hit : s.reg (upper 0)=.nil <;>
    simp [mark,Script.exec,assign,Atom.exec,Assignment.eval,Comparison.target,zero,marked,ResidentCommands.marker,hit]

theorem init_runs (s : Mem) :
    ∃a,(init.code (upper 2)).Runs s a 4 s.size ∧ a.heap=s.heap ∧ Ready a (s.reg (upper 0)) := by
  let v := s.put (upper 2) .nil
  have ev : init.exec s=some (marked v) := by
    change (assign (.clear (upper 2)) : Code).exec s >>= mark.exec=_
    exact mark_exec v (by simp [v,Store.put])
  exact ⟨_,(init.sound (upper 2) ev).1,rfl,by simp [Ready,marked,v,Store.put]⟩

theorem test_nil {s : Mem} (ok : Ready s .nil) : more.target s=some false := by
  simp [more,Comparison.target,ok.2.1,ok.2.2,ResidentCommands.marker]
theorem test_cons {s : Mem} {a} (ok : Ready s (.ptr a)) : more.target s=some true := by
  simp [more,Comparison.target,ok.2.1,ok.2.2,ResidentCommands.marker]

theorem body_runs {s : Mem} {a b : ℕ} {row chunk : Cell} (cursor : Ready s (.ptr a))
    (rd : s.heap.lookup a=some row) (ptr : row 4=.ptr b) (next : s.heap.lookup b=some chunk)
    {v k peak} (exec : Write.program.Runs (call (fetched s row chunk)) v k peak) :
    ∃t,body.Runs s t (k+20) peak ∧ t.heap=v.heap ∧ Ready t (row 0) := by
  let x := fetched s row chunk
  have ev := fetch_exec cursor.1 rd ptr next
  let z := v.extend (x.extra (K:=3))
  have inner := Write.program.bank_runs (x.extra (K:=3)) exec
  rw [call,Store.extend_base] at inner
  have keep (j) : z.reg (upper j)=x.reg (upper j) := high v (x.extra (K:=3)) j
  have zero : z.reg (upper 2)=.nil := (keep 2).trans (by simp [x,fetched,Store.put,pin,pair,cursor.2.1])
  have tail : z.reg (upper 0)=row 0 := (keep 0).trans (by simp [x,fetched,Store.put])
  have run := Routine.seq_runs (upper 2) (fetch.sound (upper 2) ev).1
    (Routine.seq_runs (upper 2) inner (mark.sound (upper 2) (mark_exec z zero)).1)
  have sz : s.size≤peak := exec.input_size
  have room : z.size≤peak := exec.output_size
  exact ⟨_,run.mono (by change 16+1+(k+1+2)≤_;omega) (by omega),
    rfl,by simp [Ready,marked,Store.put,tail,zero]⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Batch
