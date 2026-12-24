module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverSlot
import Mathlib.Tactic

/-! Recover the actual saved body and lower boundary with two field reads from the left station. -/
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

variable {root cursor : Word} {base : Finset ℕ} {fee node : ℕ}


theorem Slot.read_at (v : Slot s.heap node ix root cursor) (arg : s.reg 136=.ptr node)
    (saved : Parked h base xs ix root cursor) (loaded : Loaded xs ix spent (numericToken ps))
    (frame : Frame base h s.heap) (seg : Segment s.heap xs) :
    ∃t,(reload.code 5).Runs s t 3 s.size ∧ Same s t ∧
      At t xs ix.finger ∧ Stored s.heap xs (.rise ix.tree) root := by
  let x := s.put 139 (encode ix.finger.base)
  let y := x.put 140 cursor
  have a : (load 136 6 139 : Code).exec s=some x := read_exec arg v.base
  have b : (load 136 7 140 : Code).exec x=some y := read_exec arg v.body
  have run : reload.exec s=some y := by simp only [reload,Script.exec,a,Option.bind_some,b]
  refine ⟨_,(reload.sound 5 run).1,⟨rfl,?_⟩,saved.reopen (s:=y) loaded frame seg rfl rfl⟩
  intro i m
  have lo := safe_ne m 139 (by decide) (by decide)
  have hi := safe_ne m 140 (by decide) (by decide)
  simp [x,y,PointerMachine.Store.put,lo,hi]

def resumeQuery : Routine R F := .seq 5 (reload.code 5) query

end Driver

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
