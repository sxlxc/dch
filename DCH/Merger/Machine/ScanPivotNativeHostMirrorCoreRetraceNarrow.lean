module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreRetraceMiddle
import Mathlib.Tactic

/-! The narrow replay keeps the tentative digit until the comparison chooses a true descendant. The exact empty-stack and suspend cases remain available even for unprotected inputs. -/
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
theorem lowered (h : Units a) (v : Active a first (.narrow lo hi) flags)
    (val : a 25=j) : Active (below.act a) first (.narrow lo (j-1)) flags := by
  have high : below.act a 15=↑(j-1) := pred_eq (h.keep ((lit 16 (-1)).kept a
    (by decide : 16≤_)) (by decide)) (i:=25) val
  have flags_ := v.2.2
  cases flags <;> try obtain ⟨set_,u,hi_,digits⟩ := flags_
  all_goals refine ⟨?_,⟨?_,high,?_⟩,?_⟩
  all_goals dsimp only [below,chain,pred,test];split
  all_goals first | exact v.1 | exact v.2.1.1 | rfl | exact v.2.2 | exact ⟨set_,u,hi_,digits⟩

theorem raised (h : Units a) (v : Active a first (.narrow lo hi) flags)
    (val : a 25=j) : Active (above.act a) first (.narrow (j+1) hi) flags := by
  have flags_ := v.2.2
  cases flags <;> try obtain ⟨set_,u,hi_,digits⟩ := flags_
  all_goals refine ⟨v.1,⟨?_,v.2.1.2.1,rfl⟩,?_⟩
  all_goals try first | exact v.2.2 | exact ⟨set_,u,hi_,digits⟩
  all_goals change a 25+a 12=↑(j+1)
  all_goals rw [val,h.one,Nat.cast_add,Nat.cast_one]

def chooseHalf (first : Bool) := middle ▷ₛ ask first ▷ₛ dispatch (commit ▷ₛ below) (commit ▷ₛ above)

theorem choose_half (h : Units a) (r : Snapshot a first read)
    (v : Active a first (.narrow lo hi) (some (z::acc))) (val : a 24=↑(hi-lo+1)) :
    let ans := Replay.narrow read lo hi (z::acc)
    Outcome ((chooseHalf first).act a) first (.narrow lo hi) ans.2 ans.1 := by
  obtain ⟨yes,u,st⟩ := v.2.2
  have edge_ := middle_eq h st val v.2.1.1
  have one := middle.kept a (by decide : 25≤_)
  have two := ask_kept (middle.act a) first
  have k := one.trans (two.lower (by decide))
  have g := h.keep k (by decide)
  have at_ := v.keep (k.lower (by decide))
  have chk := marked (h.keep one (by decide)) (r.keep (one.lower (by decide))) edge_
  let b := (ask first).act (middle.act a)
  have st' : StackAt b u (z::acc) :=
    ⟨(k _ (by decide)).trans st.high,by unfold b;rw [k 21 (by decide)];exact st.digits⟩
  have third := commit.kept b (by decide : 20≤_)
  have active : Active (commit.act b) first (.narrow lo hi) (some acc) :=
    ⟨(third _ (by decide)).trans at_.1,at_.2.1.keep (third.lower (by decide)),
      committed g st' ((k _ (by decide)).trans yes)⟩
  have ans := (commit_val b).trans ((two 25 (by decide)).trans edge_)
  dsimp only [chooseHalf,chain,Replay.narrow]
  rw [dispatched g chk]
  cases eq : ProtectedSearch.probe read (lo+(if hi-lo+1≤2*z then z-1 else z)) <;> rw [eq] at chk
  · exact found_hit chk
  · exact pause_stop at_.2.1 at_.2.2
  · exact lowered (g.keep third (by decide)) active ans
  exact raised (g.keep third (by decide)) active ans

def halving (first : Bool) :=
  test 21 13 (chooseHalf first) (test 13 21 (chooseHalf first) (lit 19 0 ▷ₛ pause))

theorem halved (h : Units a) (r : Snapshot a first read)
    (v : Active a first (.narrow lo hi) (some acc)) (val : a 24=↑(hi-lo+1)) :
    let ans := Replay.narrow read lo hi acc
    Outcome ((halving first).act a) first (.narrow lo hi) ans.2 ans.1 := by
  obtain ⟨yes,u,st⟩ := v.2.2
  dsimp only [halving,test]
  cases acc with
  | nil =>
    have end_ : a 21=1/2 := by
      have e := st.digits
      generalize eq : a 21=x at e
      cases e;rfl
    rw [h.half,end_,ite_eq_right (lt_irrefl _),ite_eq_right (lt_irrefl _)]
    exact pause_stop (v.2.1.keep ((lit 19 0).kept _ (by decide))) (show Flags _ none from rfl)
  | cons z acc =>
    have ne : a 21≠a 13 := by rw [h.half];exact st.digits.live
    rcases lt_or_gt_of_ne ne with lt|gt
    · rw [ite_eq_left lt];exact choose_half h r v val
    rw [ite_eq_right (not_lt_of_gt gt),ite_eq_left gt]
    exact choose_half h r v val

end Retrace

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
