module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamOrigin
import Mathlib.Tactic

/-! Read the two candidate samples and evaluate the scaled residual at each endpoint. The same sample rows will be used when assembling the intersection operands. -/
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

structure Triple (h : Storage) (i : ℕ) (a : HPoint) : Prop where
  x : read h i 3=some (.scalar a.x)
  y : read h i 4=some (.scalar a.y)
  d : read h i 5=some (.scalar a.d)

theorem Triple.exec {i} (sample : Triple s.heap i a) (src j k l : Reg)
    (ptr : s.reg src=.ptr i) (sx : src≠j) (sy : src≠k) (xy : j≠k) (xd : j≠l) (yd : k≠l) :
    ∃t,(triple src j k l).exec s=some t ∧ t.heap=s.heap ∧ t.reg j=.scalar a.x ∧
      t.reg k=.scalar a.y ∧ t.reg l=.scalar a.d ∧ ∀m : Reg,m≠j → m≠k → m≠l → t.reg m=s.reg m := by
  let u := s.put j (.scalar a.x)
  let v := u.put k (.scalar a.y)
  let t := v.put l (.scalar a.d)
  have px : (load src 3 j : Code).exec s=some u := read_exec ptr sample.x
  have py : (load src 4 k : Code).exec u=some v := read_exec ((Function.update_of_ne sx ..).trans ptr) sample.y
  have pd : (load src 5 l : Code).exec v=some t :=
    read_exec ((Function.update_of_ne sy ..).trans ((Function.update_of_ne sx ..).trans ptr)) sample.d
  refine ⟨t,by simp only [triple,Script.exec,px,Option.bind_some,py,pd],rfl,by simp [t,v,u,Store.put,xy,xd],
    by simp [t,v,Store.put,yd],by simp [t,Store.put],?_⟩
  intro m hx hy hd
  simp [t,v,u,Store.put,hx,hy,hd]

theorem Source.keep (src : Source s p adj right) (low : ∀j : Reg,j.val<156 → t.reg j=s.reg j)
    (base : t.reg 162=s.reg 162) : Source t p adj right :=
  ⟨⟨(low _ (by decide)).trans src.nil_,(low _ (by decide)).trans src.zero,
    by rw [low _ (by decide),src.mode],base.trans src.base⟩,
   (low _ (by decide)).trans src.px,(low _ (by decide)).trans src.py,(low _ (by decide)).trans src.pd,
   (low _ (by decide)).trans src.qx,(low _ (by decide)).trans src.qy,(low _ (by decide)).trans src.qd⟩

def draw (src dst : Reg) : Code := .seq (triple src 156 157 158) (weigh dst)

theorem draw_exec {i} (src dst : Reg) (low : src.val<150) (hi : 159≤dst.val) (bound : dst.val≤160)
    (at_ : s.reg src=.ptr i) (sample : Triple s.heap i a) (args : Source s p adj right) :
    ∃t,(draw src dst).exec s=some t ∧ t.heap=s.heap ∧ Source t p adj right ∧
      t.reg dst=.scalar (measured p adj a) ∧ (∀j : Reg,j.val<156 → t.reg j=s.reg j) ∧
      (dst≠159 → t.reg 159=s.reg 159) := by
  obtain ⟨u,run,h,tx,ty,td,k⟩ := sample.exec src 156 157 158 at_
    (by intro e;subst src;contradiction) (by intro e;subst src;contradiction) (by decide) (by decide) (by decide)
  have lowU (j : Reg) (l : j.val<156) : u.reg j=s.reg j := k j
    (by intro eq;subst j;contradiction) (by intro eq;subst j;contradiction) (by intro eq;subst j;contradiction)
  have held := args.keep lowU (k _ (by decide) (by decide) (by decide))
  have expr : Encoded u (basis p adj a) := by
    intro j
    fin_cases j
    · exact held.px
    · exact held.py
    · exact held.pd
    · exact held.qx
    · exact held.qy
    · exact held.qd
    · exact tx
    · exact ty
    exact td
  have mode : u.reg 143=.nil ↔ adj=none := by rw [held.mode];simp [rayOf]
  obtain ⟨t,done_,g,z,kept⟩ := weigh_exec dst held.nil_ mode expr
  have lowT (j : Reg) (l : j.val<156) : t.reg j=s.reg j :=
    (kept _ (by omega) (by intro eq;subst dst;omega)).trans (lowU _ l)
  have base : t.reg 162=s.reg 162 :=
    (kept _ (by decide) (by intro eq;subst dst;contradiction)).trans (k _ (by decide) (by decide) (by decide))
  exact ⟨t,by simp only [draw,Script.exec,run,done_,Option.bind_some],g.trans h,args.keep lowT base,z,lowT,
    fun ne => (kept _ (by decide) (Ne.symm ne)).trans (k _ (by decide) (by decide) (by decide))⟩

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
