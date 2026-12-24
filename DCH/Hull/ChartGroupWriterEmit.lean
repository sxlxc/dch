module

public import DCH.Hull.ChartGroupWriterCommand
import Mathlib.Tactic

/-! Install the two physical packet pointers into a fresh publication row and test the next command pointer. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
open PointerMachine HeapFrame Parametric Kinetic IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Slot.Primary (Reg Work Program)
open BucketMemory.Native.Historical (Preserves SideAt)
open Sentinels.Symbolic.RecordKeys (Row Key)
open Buckets (Config PairAt)
open scoped Classical

open Buckets.PairPage (mask mask_keep)
variable {A : Finset ℕ}
variable {m k frame z : Rows 6} {s t u : Work} {d : JoinDelete.Physical.Directory}
  {H : Rows 9} {mate : ℕ → ℕ} {i j a b : ℕ} {v : Fin 6 → Word} {c : Config} {fb : Row}
  {p r : Point} {ps xs ys : List Point} {w w' : Word} {ids : List ℕ} {xs' : List ℕ}

open Outer.Catalog (SCall)
variable {ch : Native.Change} {changes : List Native.Change} {calls rest : List SCall}
  {h : ℕ}


def storeArgs : Script26 := ops [.assignment (.copy 22 0),.assignment (.clear 1),
  .assignment (.copy 20 2),.assignment (.copy 16 3)]
def next : Script26 := .seq (ops [.assignment (.copy 7 22),.assignment (.clear 6)])
  (.branch (.equal 21 6) (assign (.constant 1 9)) (assign (.clear 9)))
def another : Comparison 26 := .equal 9 6

def stored (s : Bank) :=
  (((s.put 0 (s.reg 22)).put 1 .nil).put 2 (s.reg 20)).put 3 (s.reg 16)
def moved (s : Bank) :=
  ((s.put 22 (s.reg 7)).put 6 .nil).put 9 (Slot.Batch.bit (s.reg 21) .nil)

theorem next_ok (s : Bank) :
    (next.code 0).Runs s (moved s) 7 s.size ∧
      another.target (moved s)=some (decide (s.reg 21≠.nil)) := by
  have ev : next.exec s=some (moved s) := by
    by_cases eq : s.reg 21=.nil <;>
      simp [next,ops,assign,Script.exec,Atom.exec,Assignment.eval,Comparison.target,Store.put,
        Slot.Batch.bit,moved,eq]
  refine ⟨(next.sound 0 ev).1,?_⟩
  by_cases eq : s.reg 21=.nil <;>
    simp [another,Comparison.target,Store.put,Slot.Batch.bit,moved,eq]

def emitCommand : Program26 := .seq 0 (storeArgs.code 0) (.seq 0 (push.bank 10) (next.code 0))
def issue : Program26 := .seq 0 readCommand emitCommand
def writeQueue : Program26 := .repeatWhile another 0 issue

theorem emitCommand_runs (s : Bank) (room : Buffer A (core s) m frame)
    (ctx : Context c (mask m A) fb h s) {cmd : SCall} (ready : Ready c (mask m A) fb (s.reg 22) calls)
    (done_ : Presents c (mask m A) fb (s.reg 20) (s.reg 16) cmd) :
    ∃t k,emitCommand.Runs s t 34 (s.size+1) ∧ Buffer A (core t) k frame ∧ Preserves m k ∧
      Context c (mask k A) fb h t ∧ t.reg 21=s.reg 21 ∧
      another.target t=some (decide (t.reg 21≠.nil)) ∧ Ready c (mask k A) fb (t.reg 22) (cmd::calls) := by
  have ev : storeArgs.exec s=some (stored s) := by
    simp [storeArgs,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,stored]
  obtain ⟨u,k,i,v,run,out,ext,ptr,rd,part,_⟩ :=
    protected_push (core (stored s)) ⟨room.heap,room.apart,room.release,room.live⟩
  let t : Bank := u.extend (PointerMachine.Store.extra (K:=10) (stored s))
  have bank := push.bank_runs (PointerMachine.Store.extra (K:=10) (stored s)) run
  rw [core,Store.extend_base] at bank
  obtain ⟨tail,guard_⟩ := next_ok t
  have full := Routine.seq_runs 0 (storeArgs.sound 0 ev).1 (Routine.seq_runs 0 bank tail)
  refine ⟨moved t,k,full.mono le_rfl (max_le (Nat.le_add_right ..) (max_le le_rfl bank.output_size)),
    ⟨out.heap,out.apart,out.release,out.live⟩,ext,⟨ctx.top.kept ext,ctx.bottom.kept ext,ctx.unit⟩,
    rfl,guard_,_,_,ptr,rd,part 1,?_,?_⟩
  · rw [show v 2=s.reg 20 from part 2,show v 3=s.reg 16 from part 3];exact done_.kept ext
  · rw [show v 0=s.reg 22 from part 0];exact ready.more ext

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
