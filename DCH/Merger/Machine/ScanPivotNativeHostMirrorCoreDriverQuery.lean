module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverWalk
import Mathlib.Tactic

/-! The retained ordinary query actually pauses with its new finger, or crosses over to the split handler. The physical walk is charged against the exact invocation with no read of the logical rank. -/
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

def query : Routine R F := .seq 5 ((set 141 1 : Code).code 5) scanning

theorem query_follows {out k} (win : Direct.Junction.Window s.heap loc sl xs)
    (path : Dynamic.Walk way goal_ f out k)
    (args : InputsAt s xs red blue) (state : At s xs f) :
    ∃t,query.Runs s t (1000*k+4) s.size ∧ Same s t ∧ follows s t ∧ answer xs t out := by
  let u := s.put 141 (.scalar 1)
  have run : (set 141 1 : Code).exec s=some u := rfl
  have keep : Still s u := Still.put s _
  obtain ⟨t,done,same,walk,ans⟩ :=
    scan_runs win path keep.heap (args.keep keep.toSame) (state.keep keep) rfl
  have all_ := Routine.seq_runs 5 ((set 141 1 : Code).sound 5 run).1 done
  have sz : u.size=s.size := rfl
  have len : (set 141 1 : Code).cost≤2 := by decide
  exact ⟨t,all_.mono (by omega) (by simp [sz]),keep.toSame.trans same,
    (follows.put s (by decide : (141 : Reg)≠140) (.scalar 1)).trans walk,ans⟩

theorem query_runs {out k} (win : Direct.Junction.Window s.heap loc sl xs)
    (path : Dynamic.Walk way goal_ f out k)
    (args : InputsAt s xs red blue) (state : At s xs f) :
    ∃t,query.Runs s t (1000*k+4) s.size ∧ Same s t ∧ answer xs t out := by
  obtain ⟨t,run,same,_,reply⟩ := query_follows win path args state
  exact ⟨t,run,same,reply⟩

open Historical Ordinary
variable {S T : Finset Point} {G : Finset Shortcut} {p q : SiteEnd S T G}
  {ps : PayloadState S} {call : PayloadQuery ps p q} {ix : Ordinary.Index}
  {spent : ℕ} {old : Ptr → Bool × Bool}

theorem paused (win : Direct.Junction.Window s.heap loc ps.rows xs)
    (ready : Loaded xs ix spent (numericToken ps)) (prev : Marks ps.rows.size (row xs) old ps.old)
    (args : InputsAt s xs p.redExit q.blueExit) (state : At s xs ix.finger) (v : PayloadPause call) :
    ∃t,∃ (out : Ordinary.Index) (k u : ℕ),query.Runs s t (1000*k+4) s.size ∧ Same s t ∧ follows s t ∧ t.reg 141=.scalar 0 ∧
      At t xs out.finger ∧ Pause s.heap xs old ix v out k ∧ Loaded xs out u (numericToken v.saved) ∧
      1000*k+4+1000*credit out u (numericToken v.saved)≤
        1000*credit ix spent (numericToken ps)+20000000*call.answer.2+4 := by
  obtain ⟨out,k,u,pause,loaded,cost⟩ := Ordinary.suspend win ready prev v
  cases pause.2.1 with
  | pause path =>
    obtain ⟨t,run,same,walk,signal,after⟩ := query_follows win path args state
    exact ⟨t,out,k,u,run,same,walk,signal,after,pause,loaded,by omega⟩

theorem detected (win : Direct.Junction.Window s.heap loc ps.rows xs)
    (ready : Loaded xs ix spent (numericToken ps)) (prev : Marks ps.rows.size (row xs) old ps.old)
    (args : InputsAt s xs p.redExit q.blueExit) (state : At s xs ix.finger) (v : PayloadPivot call) :
    ∃t out a b j i,query.Runs s t (1000*a+4) s.size ∧ Same s t ∧ t.reg 141=.scalar (-1) ∧
      Retry ix.tree ps.rows.size old (Direct.Junction.evaluate s.heap p.redExit q.blueExit) 1 i b ∧
      Dynamic.AtRank ix.tree ps.rows.size i out j ∧
      Cut s.heap loc xs old ix v out (a+b+j) ∧
      1000*a+4+1000*(b+j)+1000*credit (close out.left) 0 (numericToken (.fresh v.left))+
      1000*credit (close out.right) 0 (numericToken (.fresh v.right))≤
        1000*credit ix spent (numericToken ps)+20000000*call.answer.2+4 := by
  obtain ⟨out,k,cut,cost⟩ := Ordinary.fork win ready prev v
  cases cut.run with
  | split path find cut_ =>
    obtain ⟨t,run,same,signal⟩ := query_runs win path args state
    exact ⟨t,out,_,_,_,_,run,same,signal,find,cut_,cut,by omega⟩

end Driver

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
