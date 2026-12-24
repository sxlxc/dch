module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverProbe
import Mathlib.Tactic

/-! Pay for the initialized search index before the exits are selected and answer either query branch on that same index. -/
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

/-- Installing the source window and querying it are separate events.
The caller can supply the exits in any extension of the installed heap. -/
theorem prepare_query (win : Direct.Junction.Window h loc sl xs) :
    ∃k ix root fee,Nonempty (Install h xs k ix root fee) ∧
      Physical.Extends h k ∧ k.keys.card≤h.keys.card+4*xs.length ∧
      fee+Dynamic.bank ix.tree≤103*xs.length+4 ∧
      ∀(s : Mem),Physical.Extends k s.heap → s.reg 140=root →
      ∀{T G} {p q : SiteEnd X T G},InputsAt s xs p.redExit q.blueExit →
      ∀call : PayloadQuery (.fresh sl) p q,∃t n due,
        beginQuery.Runs s t (1000*n+6) s.size ∧ Same s t ∧
        Reply s.heap loc xs Ordinary.all ix call t n due ∧
        1000*n+6+due≤1000*Dynamic.bank ix.tree+20000000*call.answer.2+6 := by
  obtain ⟨k,ix,root,fee,⟨i⟩,time,volume⟩ := install win.segment
  exact ⟨k,ix,root,fee,⟨i⟩,i.nodes.run.keeps,volume,time,fun _ ex r _ _ _ _ args call =>
    i.probe win ex r args call⟩

end Driver

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
