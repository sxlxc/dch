module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreRetraceAttempt
import Mathlib.Tactic

/-! The retry trampoline starts at depth one and doubles only after an inconclusive attempt. The result is the precise rank chosen by the original protected splitter. This module isolates the finite traversal computing the four threshold cutoffs. -/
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

variable {old new : Bits} {c₀ c₁ : ProtectedColoring n}
  {oldTest newTest : Ptr → Bool × Bool} {tree : Tower Ptr 0}

variable {s t v : Mem}

variable {r e q f : ℕ}

def FoundAt (P : Routine R F) (s : Mem) (c₀ c₁ : ProtectedColoring n) :=
  ∀t,Fixed s t 150 185 → ∀k : ℕ,0<k → t.reg 178=.scalar k →
  ∃u r e q f,P.Runs t u (10000*(k+1)) t.size ∧ Fixed t u 150 185 ∧
    Cutoffs u n k r e q f ∧ Agrees n (radius k) c₀.inspect (colors r e) ∧
    Agrees n (radius k) c₁.inspect (colors q f)

def againLoop (P : Routine R F) := Routine.repeatWhile (.less 167 163) 5 (.seq 5 P trial)

theorem attempt_cost : 3*(k+1)≤(attempt tree n oldTest newTest k).2 := by
  unfold attempt
  dsimp only
  omega

theorem repeat_runs (hm : c₀.Shrinks c₁) (before : Realizes tree oldTest c₀)
    (after : Realizes tree newTest c₁) (solve : FoundAt P s c₀ c₁)
    (run : Retry tree n oldTest newTest k j m) (pos : 0<k) (fixed_ : Fixed s t 150 185)
    (depth : t.reg 178=.scalar k) (active : (Comparison.less 167 163).target t=some true) :
    ∃v,(againLoop P).Runs t v (4000*m) t.size ∧ Fixed t v 150 185 ∧ v.reg 168=.scalar j := by
  induction run generalizing t with
  | @done k j cost _ r =>
    obtain ⟨u,r₀,e₀,r₁,e₁,work,one,at_,left,right⟩ := solve t fixed_ k pos depth
    obtain ⟨v,go,two,_,end_,ans⟩ := trial_runs hm before after pos left right at_
    rw [r] at ans
    have done_ : (Comparison.less 167 163).target v=some false := by
      simp [Comparison.target,ans.1,end_]
    have all_ := Routine.while_step active (Routine.seq_runs 5 work go) (Routine.while_done (reg:=5) done_)
    have price := attempt_cost (tree:=tree) (n:=n) (oldTest:=oldTest) (newTest:=newTest) (k:=k)
    rw [r] at price
    exact ⟨v,all_.mono (by dsimp only at price;omega) (by simp [two.size,one.size]),one.trans two,ans.2⟩
  | @again k j cost rest _ r _ ih =>
    obtain ⟨u,r₀,e₀,r₁,e₁,work,one,at_,left,right⟩ := solve t fixed_ k pos depth
    obtain ⟨v,go,two,next_,end_,ans⟩ := trial_runs hm before after pos left right at_
    rw [r] at ans
    obtain ⟨x,le,reg⟩ := ans
    have test_ : (Comparison.less 167 163).target v=some true := by
      have lt : x<2 := le.trans_lt (by norm_num)
      simp [Comparison.target,reg,end_,lt]
    obtain ⟨w,more,three,out⟩ := ih (by omega) (fixed_.trans (one.trans two)) next_ test_
    have all_ := Routine.while_step active (Routine.seq_runs 5 work go) more
    have price := attempt_cost (tree:=tree) (n:=n) (oldTest:=oldTest) (newTest:=newTest) (k:=k)
    rw [r] at price
    exact ⟨w,all_.mono (by dsimp only at price;omega) (by simp [two.size,one.size]),
      one.trans (two.trans three),out⟩

def boot : Code := .seq (set 167 0) (.seq (set 163 2) (set 178 1))
def replay (P : Routine R F) := Routine.seq 5 (boot.code 5) (againLoop P)

theorem replay_runs (hm : c₀.Shrinks c₁) (before : Realizes tree oldTest c₀)
    (after : Realizes tree newTest c₁) (solve : FoundAt P s c₀ c₁)
    (run : Retry tree n oldTest newTest 1 j m) :
    ∃v,(replay P).Runs s v (4000*m+6) s.size ∧ Fixed s v 150 185 ∧ v.reg 168=.scalar j := by
  let u := ((s.put 167 (.scalar 0)).put 163 (.scalar 2)).put 178 (.scalar 1)
  have seed : boot.exec s=some u := rfl
  have start_ : (Comparison.less 167 163).target u=some true := by
    norm_num [Comparison.target,u,Store.put]
  have e := bounded_ok (by decide : bounded 150 185 boot=true) seed
  obtain ⟨v,all_,stay,out⟩ := repeat_runs hm before after solve run (by decide) e
    (show u.reg 178=.scalar (1:ℕ) by rw [Nat.cast_one];rfl) start_
  have price : boot.cost=5 := rfl
  exact ⟨v,(Routine.seq_runs 5 (boot.sound 5 seed).1 all_).mono (by omega) (by simp [e.size]),
    e.trans stay,out⟩

end Retrace

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
