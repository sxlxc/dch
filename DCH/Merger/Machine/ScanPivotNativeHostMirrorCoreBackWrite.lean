module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBackCompare
import Mathlib.Tactic

/-! Install a backlink only on a full geometric match. The last station holds the guard header itself, so its successful visit closes the station stream. -/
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

def stamp : Code :=
  .branch (.equal 150 151)
    (.branch (.equal 153 154) (putField 145 0 146) (assign (.copy 146 146))) (assign (.copy 146 146))

def advance : Code := .branch (.equal 145 144) (assign (.clear 145)) (load 145 2 145)

def leave : Code := .seq stamp advance

theorem record (a : Ports s stop (z::zs) (c::xs)) (sample : Sample s.heap z.1 z.2)
    (col : (Comparison.equal 150 151).target s=some (decide (z.2.1=c.point.1)))
    (row : (Comparison.equal 153 154).target s=some (decide (z.2.2=c.point.2))) :
    ∃t,stamp.exec s=some t ∧ t.reg=s.reg ∧ Frame s.heap t.heap (z::zs) ∧
      (z.2=c.point → read t.heap z.1 0=some (.ptr c.addr)) := by
  by_cases eq : z.2=c.point
  · have live := Retained.read_live sample.choose_spec.2.1
    let t : Mem := {s with heap:=setField s.heap z.1 0 (.ptr c.addr)}
    have write : (putField 145 0 146 : Code).exec s=some t := by
      have e := putField_exec (s:=s) (b:=145) (f:=0) (v:=146) (a:=z.1) a.stations live
      have val : s.reg 146=.ptr c.addr := a.cells
      rwa [val] at e
    refine ⟨t,?_,rfl,⟨set_keys ..,?_,fun _ _ ne => read_set_other _ _ _ _ _ _ (.inr ne)⟩,
      fun _ => by simp [t,set_read live]⟩
    · simp only [stamp,Script.exec,col,row,Option.bind_some,eq,decide_true,↓reduceIte,write]
    intro i off
    have ne : i≠z.1 := fun h => off (h ▸ List.mem_cons_self)
    dsimp only [t,setField]
    split
    · rfl
    exact Finmap.lookup_insert_of_ne _ ne
  refine ⟨s.put 146 (s.reg 146),?_,by simp [Store.put],Frame.refl ..,fun h => (eq h).elim⟩
  simp only [stamp,Script.exec,col,row,Option.bind_some]
  by_cases x : z.2.1=c.point.1
  · have y : z.2.2≠c.point.2 := fun y => eq (Prod.ext x y)
    simp only [x,y,decide_true,decide_false,Bool.false_eq_true,↓reduceIte];rfl
  simp only [x,decide_false,Bool.false_eq_true,↓reduceIte];rfl

theorem advance_exec (a : Ports s stop (z::zs) xs) (path : Stream s.heap stop (z::zs)) :
    ∃t,advance.exec s=some t ∧ t.heap=s.heap ∧ Ports t stop zs xs ∧
      ∀j : Reg,j.val<144 → t.reg j=s.reg j := by
  let t := s.put 145 (first zs)
  have at_ : s.reg 145=.ptr z.1 := a.stations
  have flag : (Comparison.equal 145 144).target s=some (decide (z.1=stop)) := by
    simp [Comparison.target,at_,a.last]
  refine ⟨t,?_,rfl,⟨a.nil_,a.zero,a.last,rfl,a.cells⟩,fun j m =>
    Function.update_of_ne (by intro eq;subst j;contradiction : j≠145) ..⟩
  cases path with
  | cons _ link _ =>
    by_cases yes : z.1=stop
    · have tail : zs=[] := by simpa [yes] using link
      simp only [advance,Script.exec,flag,Option.bind_some,yes,decide_true,↓reduceIte,t,tail]
      rfl
    simp only [advance,Script.exec,flag,Option.bind_some,yes,decide_false,Bool.false_eq_true,↓reduceIte]
    exact read_exec at_ (by simpa [yes] using link)

end Backlink

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
