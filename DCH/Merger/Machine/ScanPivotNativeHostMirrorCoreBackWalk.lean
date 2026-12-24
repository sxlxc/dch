module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBackProgress
import Mathlib.Tactic

/-! The loop stops on either exhausted stream. At most the sum of the lengths many body executions are needed, with no allocation. -/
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

def loop_ : Routine R F := .repeatWhile (.less 19 147) 5 (step.code 5)

theorem walk {n : ℕ} {s : Mem} {xs : List Cell} {zs : List HullScan.Row} (a : Ports s stop zs xs)
    (old : Merger.Physical.Extends base s.heap) (jobs : Jobs base s.heap stop zs)
    (src : Input base xs) (short : zs.length+xs.length≤n) (flag : s.reg 147=.scalar (on_ zs xs)) :
    ∃t,loop_.Runs s t (49*(zs.length+xs.length)+1) s.size ∧ Frame s.heap t.heap zs ∧
      Connected t.heap zs xs ∧ ∀j : Reg,j.val<144 → t.reg j=s.reg j := by
  by_cases done_ : zs=[] ∨ xs=[]
  · have off : on_ zs xs=0 := by rcases done_ with rfl|rfl <;> simp [on_]
    have no : (Comparison.less 19 147).target s=some false := by simp [Comparison.target,flag,a.zero,off]
    refine ⟨s,(Routine.while_done (reg:=5) no).mono (by omega) le_rfl,Frame.refl ..,?_,fun _ _ => rfl⟩
    rcases done_ with rfl|rfl <;> simp [Connected]
  cases zs with | nil => exact (done_ (.inl rfl)).elim | cons z zs =>
  cases xs with | nil => exact (done_ (.inr rfl)).elim | cons c xs =>
  have enter : (Comparison.less 19 147).target s=some true := by norm_num [Comparison.target,flag,on_,a.zero]
  obtain ⟨u,ex,out,next,safe⟩ := step_exec a old jobs src
  have cap := step_cost
  by_cases lt : c.point.1<z.2.1
  · rw [Outcome,ite_eq_left lt] at out
    rw [ite_eq_left lt] at next
    obtain ⟨t,tail,frame,labels,k⟩ := walk out.2 (out.1 ▸ old) (out.1 ▸ jobs) src.tail (n:=n-1) (by simp only [List.length_cons] at short ⊢;omega) next
    have sz : u.size=s.size := congrArg (fun h => h.keys.card) out.1
    have run := Routine.while_step enter (step.sound 5 ex).1 tail
    exact ⟨t,run.mono (by simp only [List.length_cons];omega) (by simp [sz]),out.1 ▸ frame,
      labels.nextSource lt jobs,fun j m => (k j m).trans (safe j m)⟩
  rw [Outcome,ite_eq_right lt] at out
  rw [ite_eq_right lt] at next
  obtain ⟨frame,ports,stored⟩ := out
  obtain ⟨t,tail,kept,labels,k⟩ := walk ports (frame.extends_ old jobs.fresh) (frame.pass jobs.tail) src (n:=n-1) (by simp only [List.length_cons] at short ⊢;omega) next
  have sz : u.size=s.size := congrArg Finset.card frame.keys
  have run := Routine.while_step enter (step.sound 5 ex).1 tail
  exact ⟨t,run.mono (by simp only [List.length_cons];omega) (by simp [sz]),frame.trans (kept.cons _),
    labels.nextStation kept src jobs lt stored,fun j m => (k j m).trans (safe j m)⟩
termination_by n
decreasing_by all_goals simp only [List.length_cons] at short;omega

end Backlink

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
