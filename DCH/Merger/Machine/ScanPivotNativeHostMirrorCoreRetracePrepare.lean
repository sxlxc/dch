module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreRetraceNarrow
import Mathlib.Tactic

/-! The first bisection constructs the prefix stack from the actual power of two. Every later bisection reuses it. The exact width is recomputed by two scalar instructions and a branch. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Retrace
open Direct.Junction

open OracleArray OracleArray.ProbeTree.Junction
variable {X : Finset Point} {sl : Slice (SiteInput X)} {loc : Point → ℕ}
variable {xs : List ℕ} {h : Storage} {a : Ptr}

open OracleArray.ProbeTree
variable {red blue : Option Point}

open Dynamic ProtectedSearch Replay

variable {a b c d : Bank} {x y : ℝ} {n k m j lo hi u z : ℕ}
variable {P Q : Routine R F} {i l : Slot}

variable {first : Bool} {read prev now : Bits}

variable {cur : Replay.Cursor} {st : Mode} {flags : Option (List ℕ)} {acc : List ℕ}

def width := test 15 14 (lit 24 1) (ar .sub 15 14 24 ▷ₛ ar .add 24 12 24)

theorem width_eq (h : Units a) (v : Bounds a (.narrow lo hi)) :
    width.act a 24=↑(hi-lo+1) := by
  dsimp only [width,test]
  split
  next lt =>
    rw [v.2.1,v.1] at lt
    norm_cast at lt
    rw [Nat.sub_eq_zero_of_le lt.le]
    exact Nat.cast_one.symm
  next ge =>
    rw [v.2.1,v.1] at ge
    norm_cast at ge
    change a 15-a 14+a 12=_
    rw [v.2.1,v.1,h.one,Nat.cast_add,Nat.cast_one,Nat.cast_sub (le_of_not_gt ge)]

def beginPack := width ▷ₛ lit 19 1 ▷ₛ lit 20 0 ▷ₛ lit 21 (1/2) ▷ₛ ar .sub 1 12 23

theorem established (h : Units a) (v : Bounds a (.narrow lo hi)) (side : a 1=power (k+1)+1) :
    Packing (beginPack.act a) (k+1) (hi-lo+1) 0 [] := by
  refine ⟨⟨Nat.cast_zero.symm,.nil⟩,?_,width_eq h v⟩
  have keep := width.kept a (by decide : 24≤_)
  change width.act a 1-width.act a 12=_
  rw [keep 1 (by decide),keep 12 (by decide),side,h.one,add_sub_cancel_right]

def prepareStack := either 11 19 noop.prog (.seq 5 beginPack.prog packing)

def setup (k w : ℕ) : Option (List ℕ) → List ℕ × ℕ
  | some acc => (acc,0)
  | none => Replay.unpack (powers (k+1)) w 0 []

theorem initialized (h : Units a) (v : Active a first (.narrow lo hi) flags)
    (side : a 1=power (k+1)+1) :
    let ans := setup k (hi-lo+1) flags
    ∃b,RealRun prepareStack a b (20+5*ans.2) ∧ Kept a b 19 ∧
      Active b first (.narrow lo hi) (some ans.1) := by
  cases flags with
  | some acc =>
    have lt : a 11<a 19 := by rw [v.2.2.1,h.zero];norm_num
    exact ⟨a,((noop.runs a).yes _ lt).more (by change 0+1≤20+5*0;decide),.refl _ _,v⟩
  | none =>
    have done_ : ¬a 11<a 19 := by rw [v.2.2,h.zero];exact lt_irrefl _
    have pre := beginPack.kept a (by decide : 19≤_)
    obtain ⟨b,u,run,e,st⟩ := packed_run (h.keep pre (by decide)) (established h v.2.1 side)
    have keep := pre.trans (e.lower (by decide))
    have len : beginPack.cost+1+1≤20 := by decide
    exact ⟨b,(((beginPack.runs a).seq run).no _ done_).more (by dsimp only [setup];omega),keep,
      (keep 17 (by decide)).trans v.1,v.2.1.keep (keep.lower (by decide)),
      e 19 (by decide),u,st⟩

def bisect (first : Bool) := width ▷ₛ halving first

theorem bisected (h : Units a) (r : Snapshot a first read)
    (v : Active a first (.narrow lo hi) (some acc)) :
    let ans := Replay.narrow read lo hi acc
    Outcome ((bisect first).act a) first (.narrow lo hi) ans.2 ans.1 := by
  have keep := width.kept a (by decide : 24≤_)
  dsimp only [bisect,chain]
  exact halved (h.keep keep (by decide)) (r.keep (keep.lower (by decide)))
    (v.keep (keep.lower (by decide))) (width_eq h v.2.1)

end Retrace

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
