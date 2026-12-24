module

public import DCH.Merger.Machine.ScanPivotDynamicSeek
import Mathlib.Tactic

/-! Construct a tree by streaming the collected interval into short digits, then execute creation's exact first pause when the cell has two selected endpoints. Boundary cells retain open trees. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical

namespace Ordinary
open Dynamic
open ProbeTree.Replay

variable {S T : Finset Point} {G : Finset Shortcut} {p q : SiteEnd S T G}
  {s : PayloadState S} {heap : Storage} {loc : Point → ℕ}
  {xs : List ℕ} {f : PayloadQuery s p q} {z : Index} {spent : ℕ} {old : Ptr → Bool × Bool}

open EqualityIndex.Pivot.Shared.Incremental
variable {table : CandidateTable S} {i j : ℕ} {col : ℝ} {incl : Bool}

open Exchange

theorem keep {sites : HeldSites table p q} {bands : List (StoredBand S T G)}
    {book : List Descriptor} {n : ℕ}
    (stored_ : KeptPayloads table bands sites) (archive : Archive heap loc bands book n) :
    Installed heap loc table (Exchange.stored sites) book n := by
  induction stored_ generalizing n book with
  | nil =>
    cases archive
    exact .nil
  | cons arc _ ih =>
    cases archive with
    | save win ready tail => exact .cons win (.suspended ready) (ih tail)

def startIndex (xs : List ℕ) := (Dynamic.build (xs.map Ptr.cell)).1

inductive Start (heap : Storage) (loc : Point → ℕ) (xs : List ℕ) (arc : Archived table p q) :
    Descriptor → ℕ → ℕ → Prop
  | opened (edge : (signal p).crossing=true ∨ (signal q).crossing=true) :
    Start heap loc xs arc (vacant (startIndex xs)) 0 (Dynamic.bank (startIndex xs))
  | paused {f : PayloadQuery (.fresh arc.saved.rows) p q}
      (v : PayloadPause f) {next k u} (eq : arc.saved=v.saved)
      (run : Stop (loc:=loc) heap xs v (vacant (startIndex xs)) next
        (Dynamic.bank (startIndex xs)) k u) :
    Start heap loc xs arc next k u

def setupFee (xs : List ℕ) := 2*xs.length+(Dynamic.build (xs.map Ptr.cell)).2+2

theorem startup {n : ℕ} {arc : Archived table p q}
    (init : Initial arc n) (win : Window heap loc arc.saved.rows xs) :
    ∃rec_ k u,Start heap loc xs arc rec_ k u ∧
      Present heap xs (⟨p,q,.payload arc⟩ : Exchange.Record table T G) rec_ u ∧
      setupFee xs+k+u≤7*arc.saved.rows.size+20000*n+8 := by
  obtain ⟨seq,paid⟩ := build_spec (xs.map Ptr.cell)
  have ready := Ready.fresh win seq
  rw [List.length_map] at paid
  have len := win.length
  cases init with
  | edge eq =>
    exact ⟨_,_,_,.opened eq,.boundary eq ready,by unfold setupFee startIndex;omega⟩
  | pause f v eq =>
    obtain ⟨_,_,_,run,post,cost⟩ := Ready.pause (s:=.fresh arc.saved.rows) win ready v
    refine ⟨_,_,_,.paused v eq run,.suspended ?_,?_⟩
    · change Ready heap xs arc.saved _ _
      rw [eq]
      exact post
    · unfold setupFee
      omega

end Ordinary

end DCH.Merger.Physical.PaperReplace.Direct.Junction
