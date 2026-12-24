module

public import DCH.Parametric.BucketPlacement
import Mathlib.Tactic

/-! A finite loop feeds the descriptors of a saved incidence list to a
bucket operation. The cursor lives above the callee's registers. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BucketMemory.Native.Walk
open PointerMachine HeapFrame Merger.Physical.BridgeCode Parametric Incidence
open Registry.Native (Directory Entry front names Cells)
open scoped Classical
abbrev Mem := Store 43 6
abbrev Code := Script 43 6

def fetch : Code := ops [.read 39 0 0,.read 39 1 39]
def opened (s : Mem) (c : Directory) (x : Entry) (xs : List Entry) :=
  (s.put 0 (.ptr (c.nodes.address x.site))).put 39 (front xs)
def ready (s : Mem) (xs : List Entry) := s.reg 39=front xs ∧ s.reg 42=.nil ∧ s.reg 41=ResidentCommands.marker (front xs)
def body (op : Routine 39 6) : Routine 43 6 := .seq 42 (fetch.code 42) (.seq 42 (op.bank 4) (ResidentCommands.mark.code 42))
def loop (op : Routine 39 6) := Routine.repeatWhile ResidentCommands.test 42 (body op)
def program (op : Routine 39 6) : Routine 43 6 := .seq 42 (ResidentCommands.init.code 42) (loop op)

theorem test_nil {s : Mem} (r : ready s []) : ResidentCommands.test.target s=some false := by
  simp [ResidentCommands.test,Comparison.target,r.2.2,r.2.1,ResidentCommands.marker,front]
theorem test_cons {s : Mem} {x xs} (r : ready s (x::xs)) : ResidentCommands.test.target s=some true := by
  simp [ResidentCommands.test,Comparison.target,r.2.2,r.2.1,ResidentCommands.marker,front]

theorem intro_runs (s : Mem) {xs} (ptr : s.reg 39=front xs) :
    ∃a,(ResidentCommands.init.code 42).Runs s a 4 s.size ∧ a.heap=s.heap ∧ ready a xs := by
  let z := s.put 42 .nil
  have ev : ResidentCommands.init.exec s=some (ResidentCommands.marked z) := by
    change (assign (.clear 42)).exec s >>= ResidentCommands.mark.exec = _
    exact (show (assign (.clear 42)).exec s=some z from rfl) ▸ ResidentCommands.mark_exec z rfl
  exact ⟨_,(ResidentCommands.init.sound 42 ev).1,rfl,ptr,rfl,congrArg ResidentCommands.marker ptr⟩

theorem step_runs {s : Mem} {c x xs} {op : Routine 39 6} (r : ready s (x::xs)) (cells : Cells c s.heap (x::xs))
    {v k peak} (call : op.Runs ((opened s c x xs).base (K:=4)) v k peak) :
    ∃t,(body op).Runs s t (k+8) peak ∧ t.heap=v.heap ∧ ready t xs := by
  let a := opened s c x xs
  have ev : fetch.exec s=some a := by simp [fetch,ops,Script.exec,Atom.exec,r.1,front,cells.1,Registry.Native.packetRow,Store.put,a,opened]
  let b := v.extend (a.extra (K:=4))
  have lift := op.bank_runs (a.extra (K:=4)) call
  rw [Store.extend_base] at lift
  have z : b.reg 42=.nil := (Incremental.NeighborPayload.bank_high (K:=4) a v 42 (by decide)).trans r.2.1
  have cursor : b.reg 39=front xs := (Incremental.NeighborPayload.bank_high (K:=4) a v 39 (by decide)).trans rfl
  have full := Routine.seq_runs 42 (fetch.sound 42 ev).1 (Routine.seq_runs 42 lift (ResidentCommands.mark.sound 42 (ResidentCommands.mark_exec b z)).1)
  have initial : s.size≤peak := call.input_size
  have last : b.size≤peak := call.output_size
  exact ⟨_,full.mono (by change 4+1+(k+1+2)≤_;omega) (by change max s.size (max peak b.size)≤_;omega),rfl,
    cursor,z,congrArg ResidentCommands.marker cursor⟩

theorem cells_move {c h k A B xs} (old : Cells c h xs) (free : Disjoint (names xs) A)
    (f : ResidentFleet.Frame h k A B) : Cells c k xs ∧ Disjoint (names xs) B :=
  ⟨old.mono (fun i hi => f.rows i (old.live hi) (Finset.disjoint_left.mp free hi)),
    Finset.disjoint_left.mpr (fun _ hi => f.free (old.live hi) (Finset.disjoint_left.mp free hi))⟩

end DCH.IntervalTree.BucketMemory.Native.Walk
