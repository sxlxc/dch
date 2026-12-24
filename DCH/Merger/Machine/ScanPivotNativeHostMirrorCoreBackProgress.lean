module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBackStep
import Mathlib.Tactic

/-! Order discharges both merge branches. A matching backlink survives the remaining traversal because the station addresses are distinct. -/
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

theorem Connected.nextSource (after : Connected k (z::zs) xs)
    (lt : c.point.1<z.2.1) (jobs : Jobs base h stop (z::zs)) : Connected k (z::zs) (c::xs) := by
  intro q mq p mp eq
  rcases List.mem_cons.mp mp with rfl|later
  · have low : z.2.1≤q.2.1 := by
      rcases List.mem_cons.mp mq with rfl|m
      · exact le_rfl
      exact ((List.pairwise_cons.mp jobs.sorted).1 q m).le
    rw [eq] at low
    exact (lt.not_ge low).elim
  exact after q mq p later eq

theorem Connected.nextStation (after : Connected k zs (c::xs)) (frame : Frame j k zs)
    (src : Input base (c::xs)) (jobs : Jobs base h stop (z::zs)) (ge : ¬c.point.1<z.2.1)
    (stored : z.2=c.point → read j z.1 0=some (.ptr c.addr)) : Connected k (z::zs) (c::xs) := by
  intro q mq p mp eq
  rcases List.mem_cons.mp mq with rfl|later
  · rcases List.mem_cons.mp mp with rfl|tail
    · unfold FingerTree.Code.read
      rw [frame.off _ (List.nodup_cons.mp jobs.unique).1]
      exact stored eq
    have lt := (List.pairwise_cons.mp src.sorted).1 p tail
    rw [←eq] at lt
    exact (ge lt).elim
  exact after _ later _ mp eq

theorem step_exec (a : Ports s stop (z::zs) (c::xs)) (old : Merger.Physical.Extends base s.heap)
    (jobs : Jobs base s.heap stop (z::zs)) (src : Input base (c::xs)) :
    ∃t,step.exec s=some t ∧ Outcome s t stop z zs c xs ∧
      t.reg 147=.scalar (if c.point.1<z.2.1 then on_ (z::zs) xs else on_ zs (c::xs)) ∧
      ∀j : Reg,j.val<144 → t.reg j=s.reg j := by
  obtain ⟨u,one,out,kept⟩ := move_exec a old jobs src
  obtain ⟨two,rest⟩ := out.still
  exact ⟨_,by simp only [step,Script.exec,one,two,Option.bind_some],rest,rfl,fun j m =>
    (Function.update_of_ne (by intro eq;subst j;contradiction : j≠147) ..).trans (kept _ m)⟩

end Backlink

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
