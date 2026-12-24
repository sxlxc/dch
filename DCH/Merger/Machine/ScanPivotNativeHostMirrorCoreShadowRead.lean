module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreShadowFormula
import Mathlib.Tactic

/-! The abstract flank is decoded by two ordinary payload projections from the same source record. No edge slope needs to be stored. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Shadow
open HullScan EqualityIndex Direct.Junction

theorem has_payload {h i p} (found : payloadAt h i=some p) : ∃a,HasPayload h ⟨i,a,p⟩ := by
  unfold payloadAt at found
  cases root : read h i 0 with
  | none => simp [root] at found
  | some tag =>
    cases tag with
    | nil | scalar => simp [root] at found
    | ptr a =>
      cases data : h.lookup a with
      | none => simp [root,data] at found
      | some row =>
        cases x : row 0 with
        | nil | ptr => simp [root,data,x] at found
        | scalar b =>
          cases y : row 1 with
          | nil | ptr => simp [root,data,x,y] at found
          | scalar c =>
            have eq : (b,c)=p := by simpa [root,data,x,y] using found
            subst p
            exact ⟨a,root,row,data,x,y⟩

def values (src x y d : Reg) : Code := .seq (getX src x) (.seq (ContactPartners.getY src y) (set d 1))

theorem values_exec (s : Mem) {p i} {src x y d : Reg} (found : payloadAt s.heap i=some p)
    (ptr : s.reg src=.ptr i) (sx : src≠x) (xy : x≠y) (xd : x≠d) (yd : y≠d) :
    ∃t,(values src x y d).exec s=some t ∧ t.heap=s.heap ∧
      t.reg x=.scalar p.1 ∧ t.reg y=.scalar p.2 ∧ t.reg d=.scalar 1 ∧
      ∀j : Reg,j≠x → j≠y → j≠d → t.reg j=s.reg j := by
  obtain ⟨a,data⟩ := has_payload found
  let u := (s.put x (.ptr a)).put x (.scalar p.1)
  let v := (u.put y (.ptr a)).put y (.scalar p.2)
  have one : (getX src x).exec s=some u := getX_exec data ptr
  have held : u.reg src=.ptr i := by simp [u,Store.put,sx,ptr]
  have two : (ContactPartners.getY src y).exec u=some v := ContactPartners.getY_exec (s:=u) data held
  refine ⟨v.put d (.scalar 1),?_,rfl,?_,?_,by simp [Store.put],?_⟩
  · simp only [values,Script.exec,one,two,Option.bind_some]
    rfl
  · simp [v,u,Store.put,xy,xd]
  · simp [v,Store.put,yd]
  intro j hx hy hd
  simp [v,u,Store.put,hx,hy,hd]

end Shadow

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
