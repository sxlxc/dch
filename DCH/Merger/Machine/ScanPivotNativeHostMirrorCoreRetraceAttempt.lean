module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreRetraceMarshal
import Mathlib.Tactic

/-! A deterministic replay attempt from four real measured cutoffs. The result word and retry flag agree with the very same Dynamic.attempt. The next depth is doubled by addition. -/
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

def attemptCode : Routine R F := .seq 5 (marshal.code 5) runTrial

def finish : Code := .seq (set 163 2) (assign (.arithmetic .add 160 160 178))

def trial : Routine R F := .seq 5 attemptCode (finish.code 5)

def Report (s : Mem) : Option ℕ → Prop
  | none => ∃v,v≤(1:ℝ) ∧ s.reg 167=.scalar v
  | some j => s.reg 167=.scalar 2 ∧ s.reg 168=.scalar j

theorem trial_runs (hm : c₀.Shrinks c₁) (before : Realizes tree oldTest c₀)
    (after : Realizes tree newTest c₁) (pos : 0<k)
    (left : Agrees n (radius k) c₀.inspect (colors r e)) (right : Agrees n (radius k) c₁.inspect (colors q f))
    (v : Cutoffs s n k r e q f) :
    ∃t,trial.Runs s t (650*k+260) s.size ∧ Fixed s t 150 185 ∧
      t.reg 178=.scalar ↑(k+k) ∧ t.reg 163=.scalar 2 ∧ Report t (attempt tree n oldTest newTest k).1 := by
  obtain ⟨b,run,out,count⟩ := scalar_attempt hm before after pos left right (views n k r e q f) rfl rfl
  let u := fill s b
  have depth : u.reg 160=.scalar k := (fill_reg s b 10).trans (congrArg Word.scalar count)
  let t := (u.put 163 (.scalar 2)).put 178 (.scalar ↑(k+k))
  have close : finish.exec u=some t := by
    simp [finish,BridgeCode.set,assign,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,
      t,Store.put,depth]
  have init := (marshal.sound 5 (marshal_exec v)).1
  have one := Routine.seq_runs 5 init (run s)
  have two := Routine.seq_runs 5 one (finish.sound 5 close).1
  have price : marshal.cost+1+1+finish.cost≤80 := by decide
  refine ⟨t,two.mono (by omega) (by simp [u,fill,Store.size]),
    (fill_frame s b).trans (bounded_ok (by decide : bounded 150 185 finish=true) close),rfl,rfl,?_⟩
  cases he : (attempt tree n oldTest newTest k).1 <;> rw [he] at out
  · exact ⟨_,out,fill_reg s b 17⟩
  obtain ⟨tag,j⟩ := out
  exact ⟨(fill_reg s b 17).trans (congrArg Word.scalar tag),
    (fill_reg s b 18).trans (congrArg Word.scalar j)⟩

end Retrace

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
