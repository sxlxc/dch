module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreRetraceStride
import Mathlib.Tactic

/-! Each growing replay step follows both deterministic pair decisions. Its output cursor, mode and empty stack match the very same Replay.step. -/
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

def below := lit 16 (-1) ▷ₛ pred 25 15
def above := lit 16 (-1) ▷ₛ ar .add 25 12 14
def extend := mv 24 14 ▷ₛ ar .add 16 16 16 ▷ₛ pred 25 15

theorem below_active (h : Units a) (v : Active a first (.grow lo hi z) none)
    (val : a 25=j) : Active (below.act a) first (.narrow lo (j-1)) none := by
  have high : below.act a 15=↑(j-1) := pred_eq (h.keep ((lit 16 (-1)).kept a
    (by decide : 16≤_)) (by decide)) (i:=25) val
  refine ⟨?_,⟨?_,high,?_⟩,?_⟩
  all_goals dsimp only [below,chain,pred,test];split
  all_goals first | exact v.1 | exact v.2.1.1 | rfl | exact v.2.2

theorem above_active (h : Units a) (v : Active a first (.grow lo hi z) none)
    (val : a 25=j) : Active (above.act a) first (.narrow (j+1) hi) none := by
  refine ⟨v.1,⟨?_,v.2.1.2.1,rfl⟩,v.2.2⟩
  change a 25+a 12=↑(j+1)
  rw [val,h.one,Nat.cast_add,Nat.cast_one]

theorem extended (h : Units a) (v : Active a first (.grow lo hi z) none)
    (low : a 24=u) (val : a 25=j) : Active (extend.act a) first (.grow u (j-1) (2*z)) none := by
  have high : extend.act a 15=↑(j-1) := pred_eq (h.keep ((mv 24 14 ▷ₛ ar .add 16 16 16).kept a
    (by decide : 14≤_)) (by decide)) (i:=25) val
  have double : a 16+a 16=↑(2*z) := by rw [v.2.1.2.2];push_cast;ring
  refine ⟨?_,⟨?_,high,?_⟩,?_⟩
  all_goals dsimp only [extend,chain,pred,test];split
  all_goals first | exact v.1 | exact low | exact double | exact v.2.2

def farther (first : Bool) := farEdge ▷ₛ ask first ▷ₛ dispatch extend above

theorem farther_step (h : Units a) (r : Snapshot a first read) (v : Active a first (.grow lo hi z) none)
    (val : a 25=j) : let m := max (j+1) (hi+1-z)
    Outcome ((farther first).act a) first (.grow lo hi z) none
      (match ProtectedSearch.probe read m with
       | .found i => .found i
       | .suspend => .pause
       | .left => .next (.grow (j+1) (m-1) (2*z))
       | .right => .next (.narrow (m+1) hi)) := by
  dsimp only
  obtain ⟨low,edge_⟩ := far_edge h v.2.1 val
  have one := farEdge.kept a (by decide : 24≤_)
  have two := ask_kept (farEdge.act a) first
  have k := one.trans (two.lower (by decide))
  have g := h.keep k (by decide)
  have at_ := v.keep (k.lower (by decide))
  have chk := marked (h.keep one (by decide)) (r.keep (one.lower (by decide))) edge_
  have ans := (two 25 (by decide)).trans edge_
  have inc := (two 24 (by decide)).trans low
  dsimp only [farther,chain]
  rw [dispatched g chk]
  cases eq : ProtectedSearch.probe read (max (j+1) (hi+1-z)) <;> rw [eq] at chk
  · exact found_hit chk
  · exact pause_stop at_.2.1 at_.2.2
  · exact extended g at_ inc ans
  exact above_active g at_ ans

def growth (first : Bool) := lit 19 0 ▷ₛ nearEdge ▷ₛ ask first ▷ₛ dispatch below (farther first)

theorem growing (h : Units a) (r : Snapshot a first read) (v : Active a first (.grow lo hi z) flags) :
    Outcome ((growth first).act a) first (.grow lo hi z) none (Replay.step read (.grow lo hi z)) := by
  let b := (lit 19 0).act a
  have active : Active b first (.grow lo hi z) none := ⟨v.1,v.2.1.keep
    ((lit 19 0).kept _ (by decide)),rfl⟩
  have pre : Kept a b 19 := (lit 19 0).kept _ (by decide)
  have edge_ := near_edge (h.keep pre (by decide)) active.2.1
  have one := nearEdge.kept b (by decide : 25≤_)
  have two := ask_kept (nearEdge.act b) first
  have k := one.trans (two.lower (by decide))
  have g := h.keep (pre.trans (k.lower (by decide))) (by decide)
  have at_ := active.keep (k.lower (by decide))
  have first_ := pre.trans (one.lower (by decide))
  have chk := marked (h.keep first_ (by decide)) (r.keep (first_.lower (by decide))) edge_
  have ans := (two 25 (by decide)).trans edge_
  dsimp only [growth,chain,Replay.step]
  rw [dispatched g chk]
  cases eq : ProtectedSearch.probe read (min hi (lo+z-1)) <;> rw [eq] at chk
  · exact found_hit chk
  · exact pause_stop at_.2.1 at_.2.2
  · exact below_active g at_ ans
  exact farther_step g (r.keep ((pre.trans (k.lower (by decide))).lower (by decide))) at_ ans

end Retrace

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
