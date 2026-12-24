module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBackStream
import Mathlib.Tactic

/-! Compare the true coordinates at the two cursors. Testing both coordinates prevents a crossing at the same abscissa from being labelled as a selected vertex. -/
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

structure Ports (s : Mem) (stop : ℕ) (zs : List HullScan.Row) (xs : List Cell) : Prop where
  nil_ : s.reg 5=.nil
  zero : s.reg 19=.scalar 0
  last : s.reg 144=.ptr stop
  stations : s.reg 145=first zs
  cells : s.reg 146=source xs

theorem Ports.keep (a : Ports s stop zs xs) (low : ∀j : Reg,j.val<147 → t.reg j=s.reg j) :
    Ports t stop zs xs :=
  ⟨(low _ (by decide)).trans a.nil_,(low _ (by decide)).trans a.zero,
   (low _ (by decide)).trans a.last,(low _ (by decide)).trans a.stations,(low _ (by decide)).trans a.cells⟩

def compare : Code := .seq (triple 145 150 153 152) <| .seq (getX 146 151) <|
  .seq (ContactPartners.getY 146 154) <| .seq (assign (.arithmetic .mul 151 152 151))
    (assign (.arithmetic .mul 154 152 154))

theorem compare_exec (a : Ports s stop (z::zs) (c::xs)) (point : Sample s.heap z.1 z.2)
    (ready : HasPayload s.heap c) :
    ∃t,compare.exec s=some t ∧ t.heap=s.heap ∧ (∀j : Reg,j.val<147 → t.reg j=s.reg j) ∧
      (Comparison.less 151 150).target t=some (decide (c.point.1<z.2.1)) ∧
      (Comparison.equal 150 151).target t=some (decide (z.2.1=c.point.1)) ∧
      (Comparison.equal 153 154).target t=some (decide (z.2.2=c.point.2)) := by
  obtain ⟨u,v,one,h,scaled,x,y,d,k⟩ := triple_exec s point 145 150 153 152 a.stations
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have loc : u.reg 146=.ptr c.addr := (k _ (by decide) (by decide) (by decide)).trans a.cells
  let w := (u.put 151 (.ptr c.base)).put 151 (.scalar c.point.1)
  let m := (w.put 154 (.ptr c.base)).put 154 (.scalar c.point.2)
  let n := m.put 151 (.scalar (c.point.1*v.d))
  let t := n.put 154 (.scalar (c.point.2*v.d))
  have two : (getX 146 151 : Code).exec u=some w := getX_exec (h ▸ ready) loc
  have three : (ContactPartners.getY 146 154 : Code).exec w=some m :=
    ContactPartners.getY_exec (s:=w) (by change HasPayload u.heap c;exact h ▸ ready) loc
  have four : (assign (.arithmetic .mul 151 152 151) : Code).exec m=some n := by
    simp [n,m,w,assign,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,Store.put,Function.update,d]
  have five : (assign (.arithmetic .mul 154 152 154) : Code).exec n=some t := by
    simp [t,n,m,w,assign,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,Store.put,Function.update,d]
  refine ⟨t,by simp only [compare,Script.exec,one,two,three,four,five,Option.bind_some],h,?_,?_,?_,?_⟩
  · intro j l
    have ne (i : Reg) (hi : 147 ≤ i.val) : j≠i := fun eq => (l.trans_le hi).ne (congrArg Fin.val eq)
    simp only [t,n,m,w,Store.put,Function.update_of_ne (ne 154 (by decide)),Function.update_of_ne (ne 151 (by decide))]
    exact k _ (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide))
  all_goals
    simp [Comparison.target,t,n,m,w,Store.put,Function.update,x,y,scaled.2.1,scaled.2.2,
      scaled.1.ne',mul_lt_mul_iff_left₀ scaled.1]

end Backlink

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
