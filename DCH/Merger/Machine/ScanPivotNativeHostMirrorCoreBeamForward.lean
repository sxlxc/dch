module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamProject
import Mathlib.Tactic

/-! A forward test on the trial point consumes one multiplication. Vertical rays compare heights, and other rays compare abscissae in the required direction. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Beam
open HullScan Set

variable {r : Probe} {e : Edge} {p q z : Point} {a b : HPoint} {u v x y c : ℝ}
variable {s t w : Mem}

def check (right : Bool) (yes no : Code) : Code :=
  .seq (assign (.arithmetic .mul 162 161 163)) <|
  .branch (.equal 143 5) (.branch (.less 160 163) no yes)
    (.branch (if right then .less 159 163 else .less 163 159) no yes)

def keep (s : Mem) (r : Probe) (a : HPoint) := s.put 163 (.scalar (origin r*a.d))

theorem check_exec {yes no} (ready : Supplied s r) (probe : Trial s a) :
    (check r.right yes no).exec s=(if 0≤distance r a then yes else no).exec (keep s r a) := by
  have one : (assign (.arithmetic .mul 162 161 163) : Code).exec s=some (keep s r a) := by
    simp [keep,assign,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,ready.base,probe.2.2]
  have vert : (Comparison.equal 143 5).target (keep s r a)=some (decide (r.slope=none)) := by
    simp [Comparison.target,keep,Store.put,Function.update,ready.nil_,ready.mode]
  have down : (Comparison.less 160 163).target (keep s r a)=some (decide (a.y<origin r*a.d)) := by
    simp [Comparison.target,keep,Store.put,Function.update,probe.2.1]
  have fwd : (Comparison.less 159 163).target (keep s r a)=some (decide (a.x<origin r*a.d)) := by
    simp [Comparison.target,keep,Store.put,Function.update,probe.1]
  have rev : (Comparison.less 163 159).target (keep s r a)=some (decide (origin r*a.d<a.x)) := by
    simp [Comparison.target,keep,Store.put,Function.update,probe.1]
  simp only [check,Script.exec,one,Option.bind_some,vert]
  cases h : r.slope
  · simp [h,distance,down,origin,sub_nonneg,←not_le,ite_not];split <;> rfl
  cases g : r.right <;> simp [h,g,distance,fwd,rev,origin,sub_nonneg,←not_le,ite_not] <;> split <;> rfl

def Reply (t : Mem) : Option HPoint → Prop
  | none => t.reg 162=.scalar 0
  | some z => t.reg 162=.scalar 1 ∧ Trial t z

def Runs (s : Mem) (code : Code) (res : Option HPoint) :=
  ∃t,code.exec s=some t ∧ t.heap=s.heap ∧ (∀j : Reg,j.val<150 → t.reg j=s.reg j) ∧ Reply t res

theorem Runs.before {code call : Code} {o : Option HPoint} (res : Runs t code o)
    (kept : Preserved s t) (eq : call.exec s=code.exec t) : Runs s call o := by
  obtain ⟨w,run,heap,low,ret⟩ := res
  exact ⟨w,eq.trans run,heap.trans kept.heap,fun j m => (low j m).trans (kept.low _ (by omega)),ret⟩

theorem no_hit (s : Mem) : Runs s (set 162 0) none :=
  ⟨_,rfl,rfl,fun j m => Function.update_of_ne (by intro e;subst j;contradiction : j≠162) ..,rfl⟩

theorem yes_hit (t : Trial s a) : Runs s (set 162 1) (some a) :=
  ⟨_,rfl,rfl,fun j m => Function.update_of_ne (by intro e;subst j;contradiction : j≠162) ..,rfl,t⟩

theorem witnessed {no : Code} {other : Option HPoint} (ready : Supplied s r) (probe : Trial s a)
    (rest : Runs (keep s r a) no other) :
    Runs s (check r.right (set 162 1) no) (if 0≤distance r a then some a else other) := by
  have frame : Preserved s (keep s r a) :=
    ⟨rfl,fun j m => Function.update_of_ne (by intro e;subst j;contradiction : j≠163) ..,rfl⟩
  by_cases good : 0≤distance r a
  · rw [ite_eq_left good]
    have trial : Trial (keep s r a) a := probe
    exact (yes_hit trial).before frame ((check_exec ready probe).trans (by rw [ite_eq_left good]))
  rw [ite_eq_right good]
  exact rest.before frame ((check_exec ready probe).trans (by rw [ite_eq_right good]))

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
