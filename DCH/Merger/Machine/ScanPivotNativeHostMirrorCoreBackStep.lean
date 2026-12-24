module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBackWrite
import Mathlib.Tactic

/-! A zipper step on the actual station and source threads either consumes a source shell or labels and retires a station. -/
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

def move : Code := .seq compare (.branch (.less 151 150) (load 146 1 146) leave)

def Outcome (s t : Mem) (stop : ℕ) (z : HullScan.Row) (zs : List HullScan.Row) (c : Cell) (xs : List Cell) :=
  if c.point.1<z.2.1 then t.heap=s.heap ∧ Ports t stop (z::zs) xs else
    Frame s.heap t.heap (z::zs) ∧ Ports t stop zs (c::xs) ∧
      (z.2=c.point → read t.heap z.1 0=some (.ptr c.addr))

theorem move_exec (a : Ports s stop (z::zs) (c::xs)) (old : Merger.Physical.Extends base s.heap)
    (jobs : Jobs base s.heap stop (z::zs)) (src : Input base (c::xs)) :
    ∃t,move.exec s=some t ∧ Outcome s t stop z zs c xs ∧
      ∀j : Reg,j.val<144 → t.reg j=s.reg j := by
  have sample : Sample s.heap z.1 z.2 := by cases jobs.stream;assumption
  obtain ⟨u,one,h,k,test,col,row⟩ := compare_exec a sample (payload src old)
  have b := a.keep k
  by_cases lt : c.point.1<z.2.1
  · let t := u.put 146 (source xs)
    have next : read u.heap c.addr 1=some (source xs) := h ▸ SourceSplice.Extends.read old src.links.1
    have run : (load 146 1 146 : Code).exec u=some t := read_exec (show u.reg 146=.ptr c.addr from b.cells) next
    refine ⟨t,?_,?_,?_⟩
    · simp only [move,Script.exec,one,test,lt,Option.bind_some,decide_true,↓reduceIte,run]
    · rw [Outcome,ite_eq_left lt]
      exact ⟨h,b.nil_,b.zero,b.last,b.stations,rfl⟩
    intro j l
    exact (Function.update_of_ne (by intro eq;subst j;contradiction : j≠146) ..).trans (k _ (by omega))
  obtain ⟨v,two,e,frame,match_⟩ := record b (h ▸ sample) col row
  have curr : Ports v stop (z::zs) (c::xs) := b.keep fun i _ => congrFun e i
  obtain ⟨t,three,g,ports,keep⟩ := advance_exec curr (frame.stream (h ▸ jobs.stream))
  refine ⟨t,?_,?_,fun j low => (keep j low).trans ((congrFun e j).trans (k j (by omega)))⟩
  · simp only [move,Script.exec,one,test,lt,Option.bind_some,decide_false,Bool.false_eq_true,↓reduceIte,
      leave,two,three]
  rw [Outcome,ite_eq_right lt]
  exact ⟨by rw [g,←h];exact frame,ports,by rw [g];exact match_⟩

def check : Code :=
  .branch (.equal 145 5) (set 147 0) (.branch (.equal 146 5) (set 147 0) (set 147 1))

def on_ (zs : List HullScan.Row) (xs : List Cell) : ℝ :=
  if zs=[] then 0 else if xs=[] then 0 else 1

theorem check_exec (a : Ports s stop zs xs) :
    check.exec s=some (s.put 147 (.scalar (on_ zs xs))) := by
  cases zs <;> cases xs <;>
    simp [check,on_,Script.exec,Comparison.target,a.cells,a.stations,a.nil_,first,source,nextAt,
      BridgeCode.set,assign,Atom.exec,Assignment.eval]

def step : Code := .seq move check

theorem Outcome.still (out : Outcome s t stop z zs c xs) :
    let k := if c.point.1<z.2.1 then on_ (z::zs) xs else on_ zs (c::xs)
    check.exec t=some (t.put 147 (.scalar k)) ∧ Outcome s (t.put 147 (.scalar k)) stop z zs c xs := by
  by_cases lt : c.point.1<z.2.1 <;> simp only [Outcome,lt,↓reduceIte] at out ⊢
  · exact ⟨check_exec out.2,out.1,out.2.keep (fun j lt => Function.update_of_ne
      (by intro eq;subst j;contradiction : j≠147) ..)⟩
  exact ⟨check_exec out.2.1,out.1,out.2.1.keep (fun j lt => Function.update_of_ne
      (by intro eq;subst j;contradiction : j≠147) ..),out.2.2⟩

theorem step_cost : step.cost≤46 := by decide

end Backlink

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
