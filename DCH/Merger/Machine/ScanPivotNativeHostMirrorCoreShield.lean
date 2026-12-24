module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreAssembly
import Mathlib.Tactic

/-! Changing the guard fields does not alter source threads, base coordinates, owners or public references. -/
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

namespace Guide
variable {A B : List Cell} {dir l r : ℕ} {es : List Item} {m : Memory}
  {W : SourceImage I} {atlas : Atlas I (relocated φ W)}
local notation "al_" => (W.A.map (cell φ))
local notation "br_" => (W.B.map (cell φ))
local notation "handles_" => (book φ W)
local notation "pre_" => (roomsAt φ W)
local notation "shells_" => (addresses al_ br_)

structure Shield (h k : Storage) (as_ : List ℕ) : Prop where
  off : ∀i∈h.keys,i∉as_ → k.lookup i=h.lookup i
  other : ∀i (f : Fin 9),f≠6 → f≠7 → ∀w,read h i f=some w → read k i f=some w

variable {as_ : List ℕ}

theorem Shield.pass (w : Shield h k as_) {i : ℕ} {f : Fin 9} {v : Word}
    (free : i∉as_) (r : read h i f=some v) : read k i f=some v := by
  unfold FingerTree.Code.read
  rw [w.off _ (Retained.read_live r) free]
  exact r

theorem Shield.base (w : Shield h k as_) {x : Cell} (before : Base h x) : Base k x := by
  obtain ⟨row,lk,hx,hy⟩ := before
  have xx := w.other x.base 0 (by decide) (by decide) (.scalar x.point.1)
    (by simp [FingerTree.Code.read,lk,hx])
  have yy := w.other x.base 1 (by decide) (by decide) (.scalar x.point.2)
    (by simp [FingerTree.Code.read,lk,hy])
  obtain ⟨r,lr,x0⟩ := FingerTree.Code.fetch xx
  exact ⟨r,lr,x0,by simpa [FingerTree.Code.read,lr] using yy⟩

theorem Shield.ready (w : Shield m.heap k as_)
    (old : SharedHandle.Creation.Ready m I dir l r A B es) :
    SharedHandle.Creation.Ready ⟨m.regs,k⟩ I dir l r A B es := by
  have v := old.indexed
  have pending : Staged m I dir l r A B (locate es) I.visible :=
    ⟨v.legal,v.roots,v.directory,v.left,v.right,v.unique,v.reserved,v.uniqueHandle,v.separate,
      v.privateHeaders,v.refs,fun _ _ => id⟩
  have frame : SourceFrame m.heap k dir l r A B (locate es) := by
    constructor <;> intro i mi f mf v r <;> refine w.other _ _ ?_ ?_ _ r <;>
      simp at mf <;> grind
  have post := SourceFrame.staged pending frame
  refine ⟨old.legal,post.roots,post.directory,old.left,old.right,old.shells,old.handles,old.points,
    old.side,?_,old.reserved,old.separate,old.privateHeaders⟩
  intro e he
  obtain ⟨⟨b,valid⟩,back,parent,mark⟩ := old.refs e he
  refine ⟨⟨b,⟨⟨w.other _ _ (by decide) (by decide) _ valid.primary,fun d =>
    w.other _ _ (by cases d <;> decide) (by cases d <;> decide) _ (valid.shell d)⟩,
    valid.owned,fun d c inc => ⟨(valid.rows d c inc).1,w.other _ _ (by decide) (by decide) _
      (valid.rows d c inc).2.1,w.base (valid.rows d c inc).2.2⟩⟩⟩,
    fun d c inc => w.other _ _ (by decide) (by decide) _ (back d c inc),
    w.other _ _ (by decide) (by decide) _ parent,w.other _ _ (by decide) (by decide) _ mark⟩

end Guide

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
