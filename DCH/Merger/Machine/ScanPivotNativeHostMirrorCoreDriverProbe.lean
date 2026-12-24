module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverReply
import Mathlib.Tactic

/-! Start the ordinary splitter query at the installed root, including the control cost and all reserved credit on both branches. -/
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

def beginQuery : Routine R F := .seq 5 (resetBase.code 5) query

theorem clear_safe (s : Mem) : Same s (s.put 139 .nil) := by
  refine ⟨rfl,?_⟩
  intro i valid
  have ne : i≠139 := by intro e;subst i;exact (by decide : ¬safe 139) valid
  simp [PointerMachine.Store.put,ne]

theorem Install.probe (i : Install h xs k ix root fee) (win : Direct.Junction.Window h loc sl xs)
    (ex : Physical.Extends k s.heap) (port : s.reg 140=root)
    (args : InputsAt s xs p.redExit q.blueExit) (call : PayloadQuery (.fresh sl) p q) :
    ∃t n due,beginQuery.Runs s t (1000*n+6) s.size ∧ Same s t ∧
      Reply s.heap loc xs Ordinary.all ix call t n due ∧
      1000*n+6+due≤1000*Dynamic.bank ix.tree+20000000*call.answer.2+6 := by
  obtain ⟨now,loaded,pay⟩ := i.valid win ex
  obtain ⟨exec,at_⟩ := i.cursor ex s port rfl
  have keep := clear_safe s
  obtain ⟨t,n,due,run,same,post,bill⟩ :=
    response now loaded (Ordinary.all_marks _ now.length) (args.keep keep) at_ call
  have combined := Routine.seq_runs 5 (resetBase.sound 5 exec).1 run
  have cap : resetBase.cost=1 := rfl
  refine ⟨t,n,due,combined.mono (by omega) ?_,keep.trans same,post,?_⟩
  · exact max_le le_rfl le_rfl
  rw [pay] at bill
  omega

end Driver

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
