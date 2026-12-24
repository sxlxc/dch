module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamForward
import Mathlib.Tactic

/-! The finite nine-field edge test checks the two endpoints first, then a strict crossing. Its result flag and homogeneous coordinates implement the mathematical contact choice. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Beam
open HullScan Set

variable {r : Probe} {e : Edge} {p q z : Point} {a b : HPoint} {u v x y c : ℝ}
variable {s t w : Mem}

def finish (right : Bool) : Code :=
  .seq (assign (.arithmetic .mul 156 157 163)) <| .branch (.less 163 19)
    (.seq strict_.program (check right (set 162 1) (set 162 0))) (set 162 0)

def endpoint (right : Bool) (f : Form) (i : Reg) (next : Code) : Code :=
  .branch (.equal i 19) (.seq f.program (check right (set 162 1) next)) next

def select (right : Bool) : Code :=
  endpoint right left_ 156 (endpoint right right_ 157 (finish right))

theorem finish_runs (args : Ready s r a b x y) :
    Runs s (finish r.right)
      (if x*y<0 then if 0≤distance r (mix a b x y) then some (mix a b x y) else none else none) := by
  let t := s.put 163 (.scalar (x*y))
  have kept : Preserved s t :=
    ⟨rfl,fun j m => Function.update_of_ne (by intro e;subst j;contradiction : j≠163) ..,rfl⟩
  have hx : s.reg 156=.scalar x := args.loaded 6
  have hy : s.reg 157=.scalar y := args.loaded 7
  have one : (assign (.arithmetic .mul 156 157 163) : Code).exec s=some t := by
    simp [t,assign,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,hx,hy]
  have neg : (Comparison.less 163 19).target t=some (decide (x*y<0)) := by
    simp [Comparison.target,t,Store.put,Function.update,args.zero]
  by_cases strict : x*y<0
  · rw [ite_eq_left strict]
    obtain ⟨u,two,k,trial⟩ := Form.runs (f:=strict_) (by unfold Form.fits;exact ⟨by decide,by decide,by decide⟩) (args.keep kept)
    have both := kept.trans k
    have done_ := witnessed (a:=mix a b x y) (args.keep both).toSupplied trial (no_hit _)
    apply done_.before both
    simp only [finish,Script.exec,one,Option.bind_some,neg,strict,decide_true,↓reduceIte,two]
  rw [ite_eq_right strict]
  apply (no_hit t).before kept
  simp only [finish,Script.exec,one,Option.bind_some,neg,strict,decide_false,Bool.false_eq_true,↓reduceIte]

theorem endpoint_runs {f : Form} {i : Reg} {next : Code} {other : Option HPoint} {e : ℝ}
    (args : Ready s r a b x y) (fit : f.fits) (score : s.reg i=.scalar e)
    (rest : ∀t,Ready t r a b x y → Runs t next other) :
    let z := f.value (data a b x y)
    Runs s (endpoint r.right f i next) (if touches r z e then some z else other) := by
  let z := f.value (data a b x y)
  have zero : (Comparison.equal i 19).target s=some (decide (e=0)) := by
    simp [Comparison.target,score,args.zero]
  by_cases is : e=0
  · obtain ⟨u,run,k,trial⟩ := Form.runs fit args
    have frame : Preserved u (keep u r z) :=
      ⟨rfl,fun j m => Function.update_of_ne (by intro eq;subst j;contradiction : j≠163) ..,rfl⟩
    have done_ := witnessed (args.keep k).toSupplied trial (rest _ (args.keep (k.trans frame)))
    simp only [touches,is,true_and]
    apply done_.before k
    simp only [endpoint,Script.exec,zero,is,decide_true,↓reduceIte,Option.bind_some,run]
  simp only [touches,is,false_and,↓reduceIte]
  exact (rest s args).before ⟨rfl,fun _ _ => rfl,rfl⟩ (by
    simp only [endpoint,Script.exec,zero,is,decide_false,Bool.false_eq_true,↓reduceIte,Option.bind_some])

theorem select_runs (args : Ready s r a b x y) :
    Runs s (select r.right) (choose r a b x y) := by
  unfold select choose
  apply endpoint_runs (f:=left_) (i:=156) args (by unfold Form.fits;decide) (args.loaded 6)
  intro t next
  apply endpoint_runs (f:=right_) (i:=157) next (by unfold Form.fits;decide) (next.loaded 7)
  exact fun _ ready => finish_runs ready

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
