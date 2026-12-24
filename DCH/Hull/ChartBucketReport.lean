module

public import DCH.Hull.ChartBucketStable
import Mathlib.Tactic

/-! Read one four-field report from the input sequence, preserving the
cursor and the directory roots across the native chunk operation. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Stream
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys hiding Report
open Sentinels.Symbolic (Report)
open Batch (Edits atExtra Extras)
open Packet (chunkEdits ArcStack)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open scoped Classical

abbrev R := Packet.R+4
abbrev Mem := Store (R+5) 6
abbrev Prog := Routine (R+5) 6
abbrev Code := Script (R+5) 6
def low (j : Fin R) := Fin.castAdd 5 j
def high (j : Fin 5) := Fin.natAdd R j
def pin (j : Fin 47) := low (Packet.pin j)
def arg (j : Fin 12) := low (Packet.arg j)

@[simp] theorem ne_high (i j) : low i≠high j := by
  intro eq
  have h := congrArg Fin.val eq
  change i.val=R+j.val at h
  exact Nat.ne_of_lt (Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)) h
@[simp] theorem ne_low (i j) : high i≠low j := Ne.symm (ne_high _ _)
@[simp] theorem low_eq {i j} : low i=low j ↔ i=j := by simp [low]
@[simp] theorem high_eq {i j} : high i=high j ↔ i=j := by simp [high]

def load : Code := ops [.read (high 0) 1 (arg 0),.read (high 0) 2 (arg 1),.read (high 0) 3 (arg 2),
  .read (high 0) 0 (high 0),.assignment (.copy (high 1) (pin 0)),.assignment (.copy (high 2) (pin 3))]
def loaded (s : Mem) (row : Batch.Cell) :=
  (((((s.put (arg 0) (row 1)).put (arg 1) (row 2)).put (arg 2) (row 3)).put (high 0) (row 0)).put
    (pin 0) (s.reg (high 1))).put (pin 3) (s.reg (high 2))

def mark : Code := .branch (.equal (high 0) (high 4))
  (assign (.constant 1 (high 3))) (assign (.clear (high 3)))
def init : Code := .seq (assign (.clear (high 4))) mark
def more := Comparison.equal (high 3) (high 4)
def body : Prog := .seq (high 4) (load.code (high 4))
  (.seq (high 4) (Packet.publish.bank 5) (mark.code (high 4)))
def loop := Routine.repeatWhile more (high 4) body
def program : Prog := .seq (high 4) (init.code (high 4)) loop

def marked (s : Mem) := s.put (high 3) (ResidentCommands.marker (s.reg (high 0)))

structure Ready (s : Mem) (c : Config) (nav cursor : Word) : Prop where
  ptr : s.reg (high 0)=cursor
  root : s.reg (high 1)=c.root
  start : s.reg (high 2)=nav
  flag : s.reg (high 3)=ResidentCommands.marker cursor
  zero : s.reg (high 4)=.nil

variable {s : Mem} {c : Config} {epoch : Epoch} {q : Rows 6} {fb : Row} {ticket : Point→ℕ}
variable {m : Fleet} {nav : Word} {e : Extras} {N : ℕ}

private theorem mark_exec (s : Mem) (zero : s.reg (high 4)=.nil) :
    mark.exec s=some (marked s) := by
  by_cases hit : s.reg (high 0)=.nil <;>
    simp [mark,Script.exec,assign,Atom.exec,Assignment.eval,Comparison.target,zero,marked,ResidentCommands.marker,hit]

theorem init_runs (s : Mem) (root : s.reg (high 1)=c.root) :
    ∃a,(init.code (high 4)).Runs s a 4 s.size ∧ a.heap=s.heap ∧
      Ready a c (s.reg (high 2)) (s.reg (high 0)) := by
  let v := s.put (high 4) .nil
  have ev : init.exec s=some (marked v) := by
    change (assign (.clear (high 4)) : Code).exec s >>= mark.exec=_
    exact mark_exec v (by simp [v,Store.put])
  exact ⟨_,(init.sound (high 4) ev).1,rfl,by constructor <;> simp [marked,v,Store.put,root]⟩

theorem test_nil (ok : Ready s c nav .nil) : more.target s=some false := by
  simp [more,Comparison.target,ok.flag,ok.zero,ResidentCommands.marker]
theorem test_cons {i} (ok : Ready s c nav (.ptr i)) : more.target s=some true := by
  simp [more,Comparison.target,ok.flag,ok.zero,ResidentCommands.marker]

theorem body_runs {i row} (cursor : Ready s c nav (.ptr i)) (rd : s.heap.lookup i=some row)
    {v k peak} (exec : Packet.publish.Runs ((loaded s row).base (K:=5)) v k peak) :
    ∃t,body.Runs s t (k+16) peak ∧ t.heap=v.heap ∧ Ready t c nav (row 0) := by
  let x := loaded s row
  have ev : load.exec s=some x := by
    simp [load,x,loaded,arg,pin,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,cursor.ptr,rd]
  let z := v.extend (x.extra (K:=5))
  have inner := Packet.publish.bank_runs (x.extra (K:=5)) exec
  rw [show loaded s row=x from rfl,Store.extend_base] at inner
  have keep (j) : z.reg (high j)=x.reg (high j) := by simp [z,high,Store.extend,Store.extra]
  have zero : z.reg (high 4)=.nil := (keep 4).trans (by simp [x,loaded,Store.put,pin,arg,cursor.zero])
  have tail : z.reg (high 0)=row 0 := (keep 0).trans (by simp [x,loaded,Store.put,pin])
  have run := Routine.seq_runs (high 4) (load.sound (high 4) ev).1
    (Routine.seq_runs (high 4) inner (mark.sound (high 4) (mark_exec z zero)).1)
  have sz : s.size≤peak := exec.input_size
  have room : z.size≤peak := exec.output_size
  refine ⟨_,run.mono (by change 12+1+(k+1+2)≤_;omega) (by omega),rfl,?_⟩
  constructor <;> simp [marked,Store.put,tail,zero,keep,x,loaded,pin,arg,cursor.root,cursor.start]

theorem report_runs (limit : NavigationCompare.clock=N) (inj : Batch.Injective c)
    (old : Archive (atExtra c e) s.heap m epoch q fb) (stable : Stable c s.heap m epoch fb nav)
    (r : Report) {i row} (cursor : Ready s c nav (.ptr i)) (rd : q.lookup i=some row)
    (pair : PairAt q fb c.tag (row 2) (row 3) (Key.named c.tag r.lo) (Key.named c.tag r.hi))
    (stack : ArcStack c q fb ticket (row 1) r.arcs.reverse)
    (safe : Batch.Safe c epoch (chunkEdits c epoch ticket r)) :
    let xs := chunkEdits c epoch ticket r
    ∃t b e' k,body.Runs s t k (Packet.peak c s.heap m xs) ∧ Ready t c nav (row 0) ∧
      Packet.Done N c q fb epoch xs s.heap t.heap m b e' k
        (Locate.clock N c epoch r.lo r.hi+36*xs.length+73) e (Packet.Keys c fb (row 2) (row 3) r) := by
  let u := (loaded s row).base (K:=5)
  have reg (j) : u.reg j=(loaded s row).reg (low j) := rfl
  have input : Packet.Input (atExtra c e) q fb epoch ticket u r := by
    constructor
    · simp [reg,loaded,pin,arg,Store.put,cursor.start]
      exact ⟨stable.index.hierarchy,stable.index.links⟩
    · simp [reg,loaded,pin,arg,Store.put,cursor.root,atExtra]
    · simp [reg,loaded,pin,arg,Store.put];exact pair
    · simp [reg,loaded,pin,arg,Store.put];exact arcs e stack
  obtain ⟨v,b,e',k,run,done⟩ := Packet.publish_runs limit (registered c e inj) u old r input (safe_extra e safe)
  obtain ⟨t,go,same,next⟩ := body_runs cursor (old.reads _ _ rd) run
  have proof := adjust done le_rfl
  refine ⟨t,b,e',k+16,go,next,?_,proof.untouched,?_,?_,?_,?_⟩
  · intro src cat keys
    apply proof.catalog src cat
    simp [reg,loaded,pin,arg,Store.put]
    exact keys
  · rw [same];exact proof.archive
  · rw [same];exact proof.step
  · rw [same];exact proof.space
  · have paid : k+c.potential b (Batch.result c epoch (chunkEdits c epoch ticket r))≤
        c.potential m epoch+Batch.price N c epoch (chunkEdits c epoch ticket r)+
          (Locate.clock N c epoch r.lo r.hi+36*(chunkEdits c epoch ticket r).length+57) := proof.paid
    omega

end DCH.Primal.Physical.ChartIndex.Buckets.Stream
