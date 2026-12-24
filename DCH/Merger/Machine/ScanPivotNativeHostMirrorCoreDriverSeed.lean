module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverInitial
public import DCH.Merger.Machine.ScanPivotDynamicStart
import Mathlib.Tactic

/-! Reproduce the suspension recorded by initial certificate creation on the installed physical tree. -/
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

variable {k j u : Storage} {b : FBody} {w : Word} {n m : ℕ}

open Historical Ordinary
variable {T : Finset Point} {G : Finset Shortcut} {p q : SiteEnd X T G}
  {ps : PayloadState X} {call : PayloadQuery ps p q} {ix : Ordinary.Index}
  {spent : ℕ} {old : Ptr → Bool × Bool} {s t : Mem}

variable {root : Word} {fee : ℕ}

theorem Install.pause (i : Install h xs k ix root fee) (win : Direct.Junction.Window h loc sl xs)
    (ex : Physical.Extends k s.heap) (port : s.reg 140=root)
    (args : InputsAt s xs p.redExit q.blueExit) {f : PayloadQuery (.fresh sl) p q}
    (v : PayloadPause f) :
    ∃t out n u,beginQuery.Runs s t (1000*n+6) s.size ∧ Same s t ∧ follows s t ∧
      At t xs out.finger ∧ Pause s.heap xs Ordinary.all ix v out n ∧
      Loaded xs out u (numericToken v.saved) ∧
      1000*n+6+1000*credit out u (numericToken v.saved)≤
        1000*Dynamic.bank ix.tree+20000000*f.answer.2+6 := by
  obtain ⟨now,loaded,pay⟩ := i.valid win ex
  obtain ⟨exec,at_⟩ := i.cursor ex s port rfl
  have keep := clear_safe s
  obtain ⟨t,out,n,u,run,same,walk,_,after,act,later,bill⟩ :=
    paused now loaded (Ordinary.all_marks _ now.length) (args.keep keep) at_ v
  have combined := Routine.seq_runs 5 (resetBase.sound 5 exec).1 run
  have cap : resetBase.cost=1 := rfl
  refine ⟨t,out,n,u,combined.mono (by omega) (max_le le_rfl le_rfl),keep.trans same,
    (follows.put s (by decide : (139 : Reg)≠140) .nil).trans walk,after,act,later,?_⟩
  rw [pay] at bill
  omega

end Driver

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
