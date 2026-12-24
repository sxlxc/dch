module

public import DCH.Merger.Machine.ReplaceSymbolicFaces
import Mathlib.Tactic

/-! FindBridge consumes eight register values. Compare the entire symbolic entry instruction, including cost, against the native register file after a routing script. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Online.Search
open PointerMachine FingerTree.Code SourceSplice BridgeCode Overlay
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference
open BridgeCode.RequestHeap (World)
open FiniteQueue (Ticket)
open scoped Classical

variable {I Y : Inputs} {p : Point} {W : World} {C : RepairBatch.Context} {e : ExecutedSearch}
  {a : Args} {v : BridgeCode.Mem} {h k t : Storage}

namespace Native

structure Snapshot (v u : Mem) (a : Args) : Prop where
  heap : u.heap=v.heap
  left : u.reg 0=.ptr a.l
  right : u.reg 1=.ptr a.r
  sources : ∀g,u.reg (header g)=v.reg (header (routed a.rev g))
  heads : ∀g f,u.reg (headReg g f)=v.reg (headReg (routed a.rev g) f)

theorem Snapshot.entry_eq {u : Mem} (got : Snapshot v u a) (m : Heap) :
    entry m (wire v.reg a)=entry m u.reg := by
  have left : u.reg 16=v.reg (header a.rev) := by
    simpa only [show header false=(16:Reg) from rfl,show routed a.rev false=a.rev by cases a.rev <;> rfl] using got.sources false
  have right : u.reg 17=v.reg (header (!a.rev)) := by
    simpa only [show header true=(17:Reg) from rfl,show routed a.rev true=(!a.rev) by cases a.rev <;> rfl] using got.sources true
  have bank (g f) : u.reg (headReg g f)=wire v.reg a (headReg g f) := by
    rw [got.heads]
    cases g <;> cases f <;> cases hr : a.rev <;> simp [wire,headReg,routed,hr,R]
  have l₀ : u.reg 24=wire v.reg a 24 := bank false false
  have l₁ : u.reg 25=wire v.reg a 25 := bank false true
  have r₀ : u.reg 26=wire v.reg a 26 := bank true false
  have r₁ : u.reg 27=wire v.reg a 27 := bank true true
  simp only [entry,got.left,got.right,left,right,l₀,l₁,r₀,r₁]
  rfl

theorem Snapshot.find {u : Mem} {m : Heap} {out : ℕ × ℕ} {k : ℕ}
    (got : Snapshot v u a) (run : Find m (wire v.reg a) out k) : Find m u.reg out k := by
  cases run with
  | done trace =>
    rw [got.entry_eq] at trace ⊢
    exact .done trace

inductive Load (v : Mem) (input : Mem) (script : Code) : Option Args → ℕ → Prop where
  | skip : Load v input script none 0
  | run {u : Mem} {a : Args} (exec : script.exec input=some u)
      (result : Snapshot v u a) : Load v input script (some a) script.cost

theorem Load.invoke {input : Mem} {script : Code} {m m' : Heap} {out : ℕ × ℕ} {k n : ℕ}
    (loaded : Load v input script (some a) n) (run : Invoke m v.reg a out m' k) :
    ∃u j,(script.code 5).Runs input u n input.size ∧
      Find m u.reg out j ∧ k=16+j+4 ∧ m'=(attach m out).ret := by
  cases loaded with
  | run exec got =>
    cases run with
    | write find_ => exact ⟨_,_,(Script.sound _ 5 exec).1,got.find find_,rfl,rfl⟩

end Native

end DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Online.Search
