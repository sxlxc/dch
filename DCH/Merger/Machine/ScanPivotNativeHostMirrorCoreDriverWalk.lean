module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverFollow
import Mathlib.Tactic

/-! The ordinary splitter search runs on a finite machine through pause or detection of a gap. Its work is proportional to the charged Dynamic.Walk path and it requires no extra heap rows. -/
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

variable {s t v : Mem} {f : Active} {z : Signal Ptr}
local notation "way" => (tape s.heap xs.head? xs.getLast?)
local notation "goal_" => (Direct.Junction.evaluate s.heap red blue)

def scanning : Routine R F := .repeatWhile (.less 19 141) 5 (dispatch.code 5)

def answer (xs : List ℕ) (t : Mem) : Option Active → Prop
  | none => t.reg 141=.scalar (-1)
  | some x => t.reg 141=.scalar 0 ∧ At t xs x

theorem scan_runs {out k} (win : Direct.Junction.Window h loc sl xs)
    (path : Dynamic.Walk (tape h xs.head? xs.getLast?) (Direct.Junction.evaluate h red blue) f out k)
    (heap : s.heap=h) (args : InputsAt s xs red blue) (state : At s xs f)
    (on : s.reg 141=.scalar 1) :
    ∃t,scanning.Runs s t (1000*k+1) s.size ∧ Same s t ∧ follows s t ∧ answer xs t out := by
  have enter : (Comparison.less 19 141).target s=some true := by
    norm_num [Comparison.target,on,args.tips.2.2.2]
  have cap : dispatch.cost≤998 := by decide
  induction path generalizing s with
  | split gap =>
    obtain ⟨t,run,exit_⟩ := dispatch_exec (heap ▸ win) args state
    rw [heap,gap] at exit_
    obtain ⟨same,signal⟩ := exit_
    have off : (Comparison.less 19 141).target t=some false := by
      norm_num [Comparison.target,signal,(args.keep same).tips.2.2.2]
    have sz : t.size=s.size := congrArg (fun h => h.keys.card) same.heap
    have full := Routine.while_step enter (dispatch.sound 5 run).1 (Routine.while_done (reg:=5) off)
    exact ⟨t,full.mono (by omega) (by simp [sz]),same,dispatch_follows run,signal⟩
  | pause stop =>
    obtain ⟨t,run,exit_⟩ := dispatch_exec (heap ▸ win) args state
    rw [heap,stop] at exit_
    obtain ⟨still,signal⟩ := exit_
    have off : (Comparison.less 19 141).target t=some false := by
      norm_num [Comparison.target,signal,(args.keep still.toSame).tips.2.2.2]
    have sz : t.size=s.size := congrArg (fun h => h.keys.card) still.heap
    have full := Routine.while_step enter (dispatch.sound 5 run).1 (Routine.while_done (reg:=5) off)
    exact ⟨t,full.mono (by omega) (by simp [sz]),still.toSame,dispatch_follows run,signal,state.keep still⟩
  | descend go _ ih =>
    obtain ⟨u,run,exit_⟩ := dispatch_exec (heap ▸ win) args state
    rw [heap,go] at exit_
    obtain ⟨same,signal,at_⟩ := exit_
    have next := args.keep same
    have active : (Comparison.less 19 141).target u=some true := by norm_num [Comparison.target,signal,next.tips.2.2.2]
    obtain ⟨t,tail,kept,moved,finish⟩ := ih (same.heap.trans heap) next at_ signal active
    have sz : u.size=s.size := congrArg (fun h => h.keys.card) same.heap
    have full := Routine.while_step enter (dispatch.sound 5 run).1 tail
    exact ⟨t,full.mono (by omega) (by simp [sz]),same.trans kept,(dispatch_follows run).trans moved,finish⟩

end Driver

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
