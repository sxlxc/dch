module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverLayout
import Mathlib.Tactic

/-! Registers of a resident search finger and the shared source tape. A paused iteration leaves both cursor words untouched. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Driver
open Shadow Direct.Junction

open OracleArray OracleArray.ProbeTree.Junction
variable {X : Finset Point} {sl : Slice (SiteInput X)} {loc : Point → ℕ}
variable {xs : List ℕ} {h : Storage} {a : Ptr}

open OracleArray.ProbeTree
variable {red blue : Option Point}

open Dynamic

structure InputsAt (s : Mem) (xs : List ℕ) (red blue : Option Point) : Prop where
  tips : Shadow.Tips s xs
  red_ : exitSample s.heap (s.reg 148) red
  blue_ : exitSample s.heap (s.reg 149) blue
  one : s.reg 142=.scalar 1

abbrev safe (j : Reg) := j.val<139 ∨ j=142 ∨ j=148 ∨ j=149

structure Same (s t : Mem) : Prop where
  heap : t.heap=s.heap
  regs : ∀j,safe j → t.reg j=s.reg j

structure Still (s t : Mem) : Prop extends Same s t where
  base : t.reg 139=s.reg 139
  body : t.reg 140=s.reg 140

structure At (s : Mem) (xs : List ℕ) (x : Active) : Prop where
  base : s.reg 139=encode x.base
  mem : member xs x.base
  root : Stored s.heap xs x.body (s.reg 140)

variable {s t v : Mem} {f : Active} {z : Signal Ptr}

theorem Same.trans (x : Same s t) (y : Same t v) : Same s v :=
  ⟨y.heap.trans x.heap,fun _ m => (y.regs _ m).trans (x.regs _ m)⟩

theorem Still.trans (x : Still s t) (y : Still t v) : Still s v :=
  ⟨x.toSame.trans y.toSame,y.base.trans x.base,y.body.trans x.body⟩

theorem Still.refl (s : Mem) : Still s s := ⟨⟨rfl,fun _ _ => rfl⟩,rfl,rfl⟩

theorem InputsAt.keep (x : InputsAt s xs red blue) (e : Same s t) : InputsAt t xs red blue := by
  refine ⟨⟨(e.regs _ (by decide)).trans x.tips.1,(e.regs _ (by decide)).trans x.tips.2.1,
    (e.regs _ (by decide)).trans x.tips.2.2.1,(e.regs _ (by decide)).trans x.tips.2.2.2⟩,?_,?_,
    (e.regs _ (by decide)).trans x.one⟩
  · rw [e.heap,e.regs _ (by decide)]
    exact x.red_
  rw [e.heap,e.regs _ (by decide)]
  exact x.blue_

theorem At.keep (x : At s xs f) (e : Still s t) : At t xs f := by
  refine ⟨e.base.trans x.base,x.mem,?_⟩
  rw [e.heap,e.body]
  exact x.root

def Leaves (s t : Mem) (xs : List ℕ) : Signal Ptr → Prop
  | .hit => Same s t ∧ t.reg 141=.scalar (-1)
  | .stop => Still s t ∧ t.reg 141=.scalar 0
  | .next x => Same s t ∧ t.reg 141=.scalar 1 ∧ At t xs x

theorem Leaves.start (x : Leaves t v xs z) (e : Still s t) : Leaves s v xs z := by
  cases z with
  | stop => exact ⟨e.trans x.1,x.2⟩
  | hit | next => exact ⟨e.toSame.trans x.1,x.2⟩

theorem safe_ne {j : Reg} (m : safe j) (k : Reg) (lo : 139≤k.val) (hi : k.val<142) : j≠k := by
  rintro rfl
  rcases m with low|rfl|rfl|rfl <;> first | omega | contradiction

theorem Still.put (s : Mem) (w : Word) : Still s (s.put 141 w) :=
  ⟨⟨rfl,fun _ m => Function.update_of_ne (safe_ne m 141 (by decide) (by decide)) ..⟩,rfl,rfl⟩

end Driver

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
