module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamWeight
import Mathlib.Tactic

/-! Restore a ray directly from the selected source record and the stored neighbor field. A nil neighbor selects the vertical formula with the vertex height as origin. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Beam
open HullScan Set

variable {r : Probe} {e : Edge} {p q z : Point} {a b : HPoint} {u v x y c : ℝ}
variable {s t w : Mem}
open Shadow EqualityIndex
variable {adj : Option Point} {right : Bool}

def restore (src axis : Reg) : Code :=
  .seq (values src 153 154 155) (assign (.copy axis 162))

def readRay (right : Bool) : Code :=
  .seq (values 144 150 151 152) <| .seq (load 144 (Shadow.field right) 143) <|
    .branch (.equal 143 5) (restore 144 151) (restore 143 150)

structure Source (s : Mem) (p : Point) (adj : Option Point) (right : Bool) :
    Prop extends Supplied s (rayOf p adj right) where
  px : s.reg 150=.scalar p.1
  py : s.reg 151=.scalar p.2
  pd : s.reg 152=.scalar 1
  qx : s.reg 153=.scalar (adj.getD p).1
  qy : s.reg 154=.scalar (adj.getD p).2
  qd : s.reg 155=.scalar 1

theorem restore_exec {j} (src axis : Reg)
    (pay : payloadAt s.heap j=some (adj.getD p)) (ptr : s.reg src=.ptr j)
    (value : s.reg axis=.scalar (origin (rayOf p adj right))) (low : src.val<150) (ax : axis.val<153)
    (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) (mode : s.reg 143=.nil ↔ adj=none)
    (px : s.reg 150=.scalar p.1) (py : s.reg 151=.scalar p.2) (pd : s.reg 152=.scalar 1) :
    ∃t,(restore src axis).exec s=some t ∧ t.heap=s.heap ∧ Source t p adj right ∧
      ∀j : Reg,j.val<150 → t.reg j=s.reg j := by
  obtain ⟨u,one,h,x,y,d,k⟩ := values_exec (x:=153) (y:=154) (d:=155) s pay ptr
    (by intro eq;subst src;contradiction) (by decide) (by decide) (by decide)
  have keep (j : Reg) (l : j.val<153) : u.reg j=s.reg j := k j
    (by intro eq;subst j;contradiction) (by intro eq;subst j;contradiction) (by intro eq;subst j;contradiction)
  let t := u.put 162 (u.reg axis)
  have held (j : Reg) (l : j.val<153) : t.reg j=s.reg j :=
    (Function.update_of_ne (by intro eq;subst j;contradiction : j≠162) ..).trans (keep j l)
  refine ⟨t,?_,h,⟨⟨(held _ (by decide)).trans nil_,(held _ (by decide)).trans zero,?_,(keep _ ax).trans value⟩,
    (held _ (by decide)).trans px,(held _ (by decide)).trans py,(held _ (by decide)).trans pd,x,y,d⟩,
    fun j l => held j (by omega)⟩
  · simp only [restore,Script.exec,one,Option.bind_some];rfl
  rw [held _ (by decide),mode]
  simp [rayOf]

theorem read_ray {i} (right : Bool) (pay : payloadAt s.heap i=some p)
    (adjacent : Shadow.edge s.heap i right adj) (ptr : s.reg 144=.ptr i)
    (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    ∃t,(readRay right).exec s=some t ∧ t.heap=s.heap ∧ Source t p adj right ∧
      ∀j : Reg,j.val<150 → j≠143 → t.reg j=s.reg j := by
  obtain ⟨u,one,h,x,y,d,k⟩ := values_exec (x:=150) (y:=151) (d:=152) s pay ptr
    (by decide) (by decide) (by decide) (by decide)
  have keep (j : Reg) (l : j.val<150) : u.reg j=s.reg j := k j
    (by intro eq;subst j;contradiction) (by intro eq;subst j;contradiction) (by intro eq;subst j;contradiction)
  have root := (keep _ (by decide)).trans ptr
  have nul := (keep _ (by decide)).trans nil_
  have base := (keep _ (by decide)).trans zero
  cases adj with
  | none =>
    let v := u.put 143 .nil
    have load_ : (load 144 (Shadow.field right) 143 : Code).exec u=some v :=
      read_exec root (h ▸ adjacent)
    have mode : v.reg 143=.nil ↔ (none : Option Point)=none := by simp [v,Store.put]
    have test : (Comparison.equal 143 5).target v=some true := by simp [Comparison.target,v,Store.put,Function.update,nul]
    have value : v.reg 151=.scalar (origin (rayOf p none right)) := by simpa [origin,rayOf,v,Store.put,Function.update] using y
    obtain ⟨t,last,g,rep,held⟩ := restore_exec (s:=v) (p:=p) (adj:=none) 144 151 (j:=i) (h ▸ pay) root value
      (by decide) (by decide) nul base mode x y d
    exact ⟨t,by simp only [readRay,Script.exec,one,load_,Option.bind_some,test,↓reduceIte,last],g.trans h,rep,
      fun j l ne => (held j l).trans ((Function.update_of_ne ne ..).trans (keep j l))⟩
  | some q =>
    obtain ⟨j,nxt,live⟩ := adjacent
    let v := u.put 143 (.ptr j)
    have load_ : (load 144 (Shadow.field right) 143 : Code).exec u=some v :=
      read_exec root (h ▸ nxt)
    have mode : v.reg 143=.nil ↔ (some q : Option Point)=none := by simp [v,Store.put]
    have test : (Comparison.equal 143 5).target v=some false := by simp [Comparison.target,v,Store.put,Function.update,nul]
    have value : v.reg 150=.scalar (origin (rayOf p (some q) right)) := by simpa [origin,rayOf,v,Store.put,Function.update] using x
    obtain ⟨t,last,g,rep,held⟩ := restore_exec (s:=v) (p:=p) (adj:=some q) 143 150 (j:=j) (h ▸ live) rfl value
      (by decide) (by decide) nul base mode x y d
    exact ⟨t,by simp only [readRay,Script.exec,one,load_,Option.bind_some,test,Bool.false_eq_true,↓reduceIte,last],g.trans h,rep,
      fun i l ne => (held i l).trans ((Function.update_of_ne ne ..).trans (keep i l))⟩

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
