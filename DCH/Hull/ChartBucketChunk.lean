module

public import DCH.Hull.ChartBucketResolve
import Mathlib.Tactic

/-! Physical implementation of both kinds of writes in a symbolic
transaction. An empty directory skips the report exactly as writeChunk
does. A retirement needs only the original stack of line descriptors. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Packet
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys (Row)
open Sentinels.Symbolic (Report blockEdits retired writeChunk powers)
open Merger.Physical.BridgeCode (Script Atom ops)
open scoped Classical

def empty := Comparison.equal (pin 0) (pin 4)
def publish : Prog := .seq (pin 4) resolve (.branch empty (.skip _ _) program)
def zeros : Code := ops [.assignment (.clear (pin 0)),.assignment (.clear (pin 1)),.assignment (.clear (pin 2))]
def retire : Prog := .seq (pin 4) (zeros.code (pin 4)) program

def edits (ticket : Point→ℕ) (r : Report) : Option ℕ → Batch.Edits
  | none => []
  | some u => blockEdits ticket r u

def chunkEdits (c : Config) (epoch : Epoch) (ticket : Point→ℕ) (r : Report) :=
  edits ticket r (Locate.destination c epoch r.lo r.hi)

theorem chunk_state (c : Config) (epoch : Epoch) (ticket : Point→ℕ) (r : Report) :
    Batch.result c epoch (chunkEdits c epoch ticket r)=
      (writeChunk baseHeap.toVerticalHeap c.point (powers c.tag) ticket epoch r).ret.data := by
  unfold chunkEdits Locate.destination Locate.location writeChunk
  dsimp only
  cases (Sentinels.Symbolic.location (powers c.tag) epoch r.lo r.hi).ret.data <;> rfl

variable {c : Config} {q : Rows 6} {fb : Row} {m : Fleet} {epoch : Epoch}
variable {N : ℕ} {ticket : Point→ℕ}

def Keys (c : Config) (fb : Row) (l r : Word) (x : Report) (src : Rows 6) :=
  PairAt src fb c.tag l r (Sentinels.Symbolic.RecordKeys.Key.named c.tag x.lo)
    (Sentinels.Symbolic.RecordKeys.Key.named c.tag x.hi)

private theorem branch_runs (limit : Sentinels.Symbolic.RecordKeys.NavigationCompare.clock=N)
    (inj : Batch.Injective c) (s : Mem) (old : Archive c s.heap m epoch q fb)
    (r : Report) (d : Option ℕ) (resolved : Resolved c q fb ticket s r d)
    (safe : Batch.Safe c epoch (edits ticket r d)) :
    let xs := edits ticket r d
    ∃t b e k,(Routine.branch empty (.skip _ _) program).Runs s t k (peak c s.heap m xs) ∧
      Done N c q fb epoch xs s.heap t.heap m b e k (36*xs.length+42) c.extra
        (Keys c fb (s.reg (pin 1)) (s.reg (pin 2)) r) := by
  cases d with
  | none =>
    have ev : empty.target s=some true := by
      simp [empty,Comparison.target,resolved.page,resolved.nil_,Registry.Native.page,Incidence.Native.ownerWord]
    have call := Routine.branch_runs (Q:=program) (P:=Routine.skip _ _) ev (Routine.skip_runs s)
    have size : s.size≤c.space s.heap m := old.index.space
    refine ⟨s,m,c.extra,1,call.mono le_rfl (by unfold peak;omega),fun _ cat _ => cat,fun _ _ => rfl,old,
      BucketMemory.Native.Transition.id old.index.joint old.index.aligned,le_rfl,?_⟩
    change 1+c.potential m epoch≤c.potential m epoch+_+42
    omega
  | some u =>
    have ptr : s.reg (pin 0)=.ptr (c.registry.nodes.address (.head u)) := resolved.page
    have ev : empty.target s=some false := by simp [empty,Comparison.target,ptr,resolved.nil_]
    obtain ⟨t,b,e,k,run,done⟩ := program_runs limit inj s old
      (by intro x;rw [ptr];simp) (resolved.lines u rfl) safe
    have call := Routine.branch_runs (Q:=program) (P:=Routine.skip _ _) ev run
    refine ⟨t,b,e,k+1,call.mono le_rfl (max_le run.input_size le_rfl),?_,done.untouched,done.archive,done.step,done.space,?_⟩
    · intro src cat keys
      apply done.catalog src cat
      intro x hx v eq
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      cases Option.some.inj eq
      exact keys
    rw [edits]
    have := done.paid
    omega

theorem publish_runs (limit : Sentinels.Symbolic.RecordKeys.NavigationCompare.clock=N)
    (inj : Batch.Injective c) (s : Mem) (old : Archive c s.heap m epoch q fb)
    (r : Report) (input : Input c q fb epoch ticket s r)
    (safe : Batch.Safe c epoch (chunkEdits c epoch ticket r)) :
    let xs := chunkEdits c epoch ticket r
    ∃t b e k,publish.Runs s t k (peak c s.heap m xs) ∧
      Done N c q fb epoch xs s.heap t.heap m b e k
        (Locate.clock N c epoch r.lo r.hi+36*xs.length+57) c.extra
        (Keys c fb (s.reg (arg 1)) (s.reg (arg 2)) r) := by
  obtain ⟨a,go,heap,lo,hi,resolved⟩ := resolve_runs limit.le s old r input
  have start : Archive c a.heap m epoch q fb := by rw [heap];exact old
  obtain ⟨t,b,e,k,run,done⟩ := branch_runs limit inj a start r _ resolved safe
  have size : s.size≤c.space s.heap m := old.index.space
  have both := Routine.seq_runs (pin 4) go run
  rw [heap] at both
  refine ⟨t,b,e,_,both.mono le_rfl (max_le (by unfold peak;omega) le_rfl),?_,done.untouched,done.archive,?_,?_,?_⟩
  · have copy := done.catalog
    rw [lo,hi] at copy
    exact copy
  · rw [←heap];exact done.step
  · rw [←heap];exact done.space
  · unfold chunkEdits
    have := done.paid
    omega

theorem retire_runs (limit : Sentinels.Symbolic.RecordKeys.NavigationCompare.clock=N)
    (inj : Batch.Injective c) (s : Mem) (old : Archive c s.heap m epoch q fb)
    (ids : List ℕ) (stack : LineStack c q (s.reg (pin 3)) ids.reverse)
    (safe : Batch.Safe c epoch (retired ids)) :
    ∃t b e k,retire.Runs s t k (peak c s.heap m (retired ids)) ∧
      Done N c q fb epoch (retired ids) s.heap t.heap m b e k (36*ids.length+48) := by
  let a := ((s.put (pin 0) .nil).put (pin 1) .nil).put (pin 2) .nil
  have init_ : zeros.exec s=some a := by
    simp [zeros,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,a]
  have ptr : ∀x,a.reg (pin 0)≠.scalar x := by simp [a,Store.put]
  have src : Payload.Source c q fb (Payload.group (a.reg (pin 0)) (a.reg (pin 1)) (a.reg (pin 2)))
      (a.reg (pin 3)) (retired ids).reverse := by
    simp [a,Store.put];exact line_source stack
  obtain ⟨t,b,e,k,run,done⟩ := program_runs limit inj a old ptr src safe
  have both := Routine.seq_runs (pin 4) (zeros.sound (pin 4) init_).1 run
  refine ⟨_,_,_,_,both.mono le_rfl (max_le run.input_size le_rfl),?_,done.untouched,done.archive,done.step,done.space,?_⟩
  · intro src cat _
    apply done.catalog src cat
    intro x hx v eq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    cases eq
  have := done.paid
  have len : (retired ids).length=ids.length := List.length_map _
  change 6+1+k+_≤_
  omega

theorem retired_failures (c : Config) (epoch : Epoch) (ids : List ℕ) :
    Batch.failures c epoch (retired ids)=[] := by
  induction ids generalizing epoch with
  | nil => rfl
  | cons i ids ih =>
    change Batch.failures c epoch ((i,none)::retired ids)=[]
    simp only [Batch.failures,Write.forced,ih]
    rfl

end DCH.Primal.Physical.ChartIndex.Buckets.Packet
