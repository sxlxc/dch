module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverStatus
import Mathlib.Tactic

/-! Native dispatch of one paired test. Pausing keeps the caller’s exact stored finger. A hit can only name a real candidate. -/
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

def Responds (s : Mem) (xs : List ℕ) (cmd : Code) (z : Signal Ptr) : Prop :=
  ∃t,cmd.exec s=some t ∧ Leaves s t xs z

def handle (l r : Code) : Code :=
  .branch (.equal 147 5) (set 141 0) <| .branch (.equal 147 19) l <|
  .branch (.equal 147 142) r (set 141 (-1))

def observe (l r : Code) : Code := .seq adjacent (handle l r)

theorem Responds.seq {l r : Code} (exec : l.exec s=some t)
    (same : Still s t) (finish : Responds t xs r z) : Responds s xs (.seq l r) z := by
  obtain ⟨v,run,ok⟩ := finish
  exact ⟨v,by simp only [Script.exec,exec,Option.bind_some,run],ok.start same⟩

theorem handle_exec {l r : Code} {x y : Signal Ptr} {q : Decision Ptr}
    (args : InputsAt s xs red blue) (ptr : s.reg 147=decision q)
    (real : ∀p,q=.found p → ∃i,p=.cell i ∧ i∈xs)
    (left : q=.left → Responds s xs l x) (right : q=.right → Responds s xs r y) :
    Responds s xs (handle l r) (decideAt q x y) := by
  have z := args.tips.2.2.2
  have n := args.tips.2.2.1
  have one := args.one
  cases q with
  | found p =>
    obtain ⟨i,rfl,_⟩ := real p rfl
    refine ⟨s.put 141 (.scalar (-1)),?_,(Still.put s _).toSame,rfl⟩
    simp [handle,Script.exec,Comparison.target,ptr,decision,encode,n,z,one,BridgeCode.set,assign,Atom.exec,Assignment.eval]
  | pause =>
    refine ⟨s.put 141 (.scalar 0),?_,Still.put s _,rfl⟩
    simp [handle,Script.exec,Comparison.target,ptr,decision,n,BridgeCode.set,assign,Atom.exec,Assignment.eval]
  | left =>
    obtain ⟨t,run,ok⟩ := left rfl
    exact ⟨_,by simp [handle,Script.exec,Comparison.target,ptr,decision,n,z,run],ok⟩
  | right =>
    obtain ⟨t,run,ok⟩ := right rfl
    exact ⟨_,by simp [handle,Script.exec,Comparison.target,ptr,decision,n,z,one,run],ok⟩

theorem observe_exec {l r : Code} {x y : Signal Ptr}
    (win : Direct.Junction.Window s.heap loc sl xs) (args : InputsAt s xs red blue)
    (valid : member xs a) (ptr : s.reg 147=encode a)
    (left : ∀t : Mem,Still s t → Responds t xs l x)
    (right : ∀t : Mem,Still s t → Responds t xs r y) :
    Responds s xs (observe l r) (decideAt (result s.heap xs red blue a) x y) := by
  obtain ⟨t,run,h,reply,keep⟩ := adjacent_exec s win valid ptr args.tips args.red_ args.blue_
  have same : Still s t := by
    refine ⟨⟨h,fun i m => keep i ?_⟩,keep _ (by decide),keep _ (by decide)⟩
    rcases m with lo|rfl|rfl|rfl
    · exact .inl (by omega)
    all_goals decide
  exact Responds.seq run same (handle_exec (args.keep same.toSame) reply
    (fun _ e => result_valid win valid e) (fun _ => left t same) (fun _ => right t same))

end Driver

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
