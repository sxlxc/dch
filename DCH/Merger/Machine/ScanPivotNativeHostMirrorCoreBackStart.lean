module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBackWalk
import Mathlib.Tactic

/-! The only arguments are the two resident headers. Read both first links, then run the merge with no allocations and no source lookups. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Creation
open BridgeCode PaperReplace PaperReplace.Direct ClippedLookup Overlay ApplyShortcuts SpliceView
open HeapFrame (Names)
open scoped Classical

variable {h k : Storage} {i : ℕ} {I : Inputs} {d : Bool} {φ : Names} {manager : Direct.Active I}
local notation "initial_" => List.toFinset (Inputs.side I d)
open BridgeCode.Capture SharedHandle.Alignment TwoSource

namespace Backlink
open HullScan
variable {base j : Storage} {stop root : ℕ} {zs ys : List HullScan.Row} {z : HullScan.Row} {c : Cell}
  {xs : List Cell} {s u t : Mem}

def startup : Code := .seq (load 144 2 145) (.seq (load 146 1 146) check)
def attach : Routine R F := .seq 5 (startup.code 5) loop_

structure Args (s : Mem) (stop root : ℕ) : Prop where
  nil_ : s.reg 5=.nil
  zero : s.reg 19=.scalar 0
  last : s.reg 144=.ptr stop
  header : s.reg 146=.ptr root

theorem attach_runs (a : Args s stop root) (old : Merger.Physical.Extends base s.heap)
    (jobs : Jobs base s.heap stop zs) (start : read s.heap stop 2=some (first zs))
    (src : SourceSplice.Thread base root xs) (ord : xs.Pairwise fun a b => a.point.1<b.point.1) :
    ∃t,attach.Runs s t (49*(zs.length+xs.length)+15) s.size ∧ Frame s.heap t.heap zs ∧
      Connected t.heap zs xs ∧ ∀j : Reg,j.val<144 → t.reg j=s.reg j := by
  let u := s.put 145 (first zs)
  let v := u.put 146 (source xs)
  let w := v.put 147 (.scalar (on_ zs xs))
  have one : (load 144 2 145 : Code).exec s=some u := read_exec a.last start
  have two : (load 146 1 146 : Code).exec u=some v := read_exec (show u.reg 146=.ptr root from a.header)
    (SourceSplice.Extends.read old src.forward.1)
  have p : Ports v stop zs xs := ⟨a.nil_,a.zero,a.last,rfl,rfl⟩
  have call : startup.exec s=some w := by simp only [startup,Script.exec,one,two,Option.bind_some,check_exec p,w]
  have args : Ports w stop zs xs := p.keep fun j l =>
    Function.update_of_ne (by intro e;subst j;contradiction : j≠147) ..
  have data : Input base xs := ⟨fun _ m => Chain.hasPayload src.cells m,src.forward.2,ord⟩
  obtain ⟨t,run,frame,conn,low⟩ := walk args old jobs data le_rfl rfl
  have all_ := Routine.seq_runs 5 (startup.sound 5 call).1 run
  have cap : startup.cost≤12 := by decide
  have size : w.size=s.size := rfl
  refine ⟨t,all_.mono (by omega) (by simp [size]),frame,conn,?_⟩
  intro j l
  have ne (i : Reg) (hi : 144 ≤ i.val) : j≠i := fun e => (l.trans_le hi).ne (congrArg Fin.val e)
  rw [low _ l]
  simp [w,v,u,Store.put,ne 145 (by decide),ne 146 (by decide),ne 147 (by decide)]

end Backlink

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
