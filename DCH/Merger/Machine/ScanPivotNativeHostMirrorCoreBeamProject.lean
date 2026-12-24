module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamDecision
import Mathlib.Tactic

/-! A single expression evaluator for each endpoint and for the strict contact. Nine operands suffice for two homogeneous triples and their signed residuals. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Beam
open HullScan Set

variable {r : Probe} {e : Edge} {p q z : Point} {a b : HPoint} {u v x y c : ℝ}
variable {s t w : Mem}

structure Form where
  X : E
  Y : E
  D : E

def Form.value (f : Form) (v : Fin 9 → ℝ) : HPoint :=
  ⟨f.X.eval v,f.Y.eval v,f.D.eval v⟩

def Form.fits (f : Form) := f.X.cells≤29 ∧ f.Y.cells≤29 ∧ f.D.cells≤29

def left_ : Form := ⟨.var 0,.var 1,.var 2⟩
def right_ : Form := ⟨.var 3,.var 4,.var 5⟩
def area : E := minor 6 5 7 2
def strict_ : Form := ⟨prod (minor 6 3 7 0) area,prod (minor 6 4 7 1) area,prod area area⟩

def data (a b : HPoint) (x y : ℝ) := coords a b ⟨x,y,b.d⟩

def Form.program (f : Form) : Code :=
  .seq (evaluate f.X 159) (.seq (evaluate f.Y 160) (evaluate f.D 161))

def Trial (s : Mem) (a : HPoint) := s.reg 159=.scalar a.x ∧ s.reg 160=.scalar a.y ∧ s.reg 161=.scalar a.d

def origin (r : Probe) := if r.slope=none then r.origin.2 else r.origin.1

structure Supplied (s : Mem) (r : Probe) : Prop where
  nil_ : s.reg 5=.nil
  zero : s.reg 19=.scalar 0
  mode : s.reg 143=.nil ↔ r.slope=none
  base : s.reg 162=.scalar (origin r)

structure Ready (s : Mem) (r : Probe) (a b : HPoint) (x y : ℝ) : Prop extends Supplied s r where
  loaded : Encoded s (data a b x y)

structure Preserved (s t : Mem) : Prop where
  heap : t.heap=s.heap
  low : ∀i : Reg,i.val<159 → t.reg i=s.reg i
  base : t.reg 162=s.reg 162

theorem Preserved.trans (u : Preserved s t) (v : Preserved t w) : Preserved s w :=
  ⟨v.heap.trans u.heap,fun i l => (v.low i l).trans (u.low i l),v.base.trans u.base⟩

theorem Ready.keep (args : Ready s r a b x y) (k : Preserved s t) : Ready t r a b x y :=
  ⟨⟨(k.low _ (by decide)).trans args.nil_,(k.low _ (by decide)).trans args.zero,
    by rw [k.low _ (by decide),args.mode],k.base.trans args.base⟩,
    fun i => (k.low _ (by change 150+i.val<159;omega)).trans (args.loaded i)⟩

theorem Form.runs {f : Form} (fits : f.fits) (arg : Ready s r a b x y) :
    ∃t,f.program.exec s=some t ∧ Preserved s t ∧ Trial t (f.value (data a b x y)) := by
  let v := data a b x y
  have below (i) : (operand i).val<159 := by change 150+i.val<159;omega
  obtain ⟨u,one,hu,nx,kx⟩ := evaluate_exec s f.X fits.1 v arg.loaded 159
  have ku (i : Reg) (lo : i.val<159) : u.reg i=s.reg i := kx _ (by omega) (fun e => lo.ne (congrArg Fin.val e))
  obtain ⟨w,two,hw,ny,ky⟩ := evaluate_exec u f.Y fits.2.1 v (fun i => (ku _ (below i)).trans (arg.loaded _)) 160
  have kw (i : Reg) (lo : i.val<159) : w.reg i=s.reg i :=
    (ky _ (by omega) (by intro eq;subst i;contradiction)).trans (ku _ lo)
  obtain ⟨t,three,ht,nd,kd⟩ := evaluate_exec w f.D fits.2.2 v (fun i => (kw _ (below i)).trans (arg.loaded _)) 161
  refine ⟨t,?_,⟨ht.trans (hw.trans hu),?_,?_⟩,
    (kd _ (by decide) (by decide)).trans ((ky _ (by decide) (by decide)).trans nx),
    (kd _ (by decide) (by decide)).trans ny,nd⟩
  · simp only [program,Script.exec,one,two,three,Option.bind_some]
  · exact fun i lo => (kd i (by omega) (by intro eq;subst i;contradiction)).trans (kw _ lo)
  exact (kd _ (by decide) (by decide)).trans ((ky _ (by decide) (by decide)).trans (kx _ (by decide) (by decide)))

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
