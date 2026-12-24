module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreRetraceSlots
import Mathlib.Tactic

/-! Composition and loop rules for scalar execution. Each rule constructs runs of the compiled finite program with no heap change. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Retrace
open Shadow Direct.Junction

open OracleArray OracleArray.ProbeTree.Junction
variable {X : Finset Point} {sl : Slice (SiteInput X)} {loc : Point → ℕ}
variable {xs : List ℕ} {h : Storage} {a : Ptr}

open OracleArray.ProbeTree
variable {red blue : Option Point}

open Dynamic ProtectedSearch Replay

variable {a b c d : Bank} {x y : ℝ} {n k m j lo hi u z : ℕ}
variable {P Q : Routine R F} {i l : Slot}

scoped infixr:60 " ▷ₛ " => chain

def Kept (a b : Bank) (n : ℕ) := ∀i : Slot,i.val<n → b i=a i

theorem Kept.refl (a : Bank) (n : ℕ) : Kept a a n := fun _ _ => rfl

theorem Kept.trans (h : Kept a b n) (e : Kept b c n) : Kept a c n :=
  fun _ p => (e _ p).trans (h _ p)

theorem Kept.lower (h : Kept a b n) (l : m≤n) : Kept a b m :=
  fun _ p => h _ (p.trans_le l)

theorem Line.kept (P : Line) (a : Bank) (l : n≤P.low) : Kept a (P.act a) n :=
  fun _ p => P.keep a _ (p.trans_le l)

structure Units (a : Bank) : Prop where
  zero : a 11=0
  one : a 12=1
  half : a 13=1/2

theorem Units.keep (h : Units a) (e : Kept a b n) (lo : 14≤n) : Units b :=
  let u := e.lower lo
  ⟨(u _ (by decide)).trans h.zero,(u _ (by decide)).trans h.one,(u _ (by decide)).trans h.half⟩

theorem RealRun.more (r : RealRun P a b n) (l : n≤k) : RealRun P a b k :=
  fun s => (r s).mono l le_rfl

theorem RealRun.seq (r : RealRun P a b n) (t : RealRun Q b c m) :
    RealRun (.seq 5 P Q) a c (n+1+m) := by
  intro s
  simpa only [max_self] using Routine.seq_runs 5 (r s) (t s)

def either (i l : Slot) (P Q : Routine R F) : Routine R F :=
  .branch (.less (port i) (port l)) P Q

theorem RealRun.yes (r : RealRun P a b n) (Q) (h : a i<a l) :
    RealRun (either i l P Q) a b (n+1) := by
  intro s
  have w := lt_test a s i l
  rw [decide_eq_true h] at w
  exact (Routine.branch_runs (Q:=Q) w (r s)).mono le_rfl (max_self _).le

theorem RealRun.no (r : RealRun Q a b n) (P) (h : ¬a i<a l) :
    RealRun (either i l P Q) a b (n+1) := by
  intro s
  have w := lt_test a s i l
  rw [decide_eq_false h] at w
  exact (Routine.branch_runs (P:=P) w (r s)).mono le_rfl (max_self _).le

def repeated (i l : Slot) (P : Routine R F) : Routine R F :=
  .repeatWhile (.less (port i) (port l)) 5 P

theorem ended (P) (h : ¬a i<a l) : RealRun (repeated i l P) a a 1 := by
  intro s
  have w := lt_test a s i l
  rw [decide_eq_false h] at w
  exact Routine.while_done w

theorem RealRun.step (r : RealRun P a b n) (t : RealRun (repeated i l P) b c m)
    (h : a i<a l) : RealRun (repeated i l P) a c (n+2+m) := by
  intro s
  have w := lt_test a s i l
  rw [decide_eq_true h] at w
  have h' := Routine.while_step w (r s) (t s)
  exact h'.mono le_rfl (by simp [fill,Store.size])

end Retrace

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
