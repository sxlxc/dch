module

public import DCH.Merger.Machine.ScanPivotDynamicAnchored
import Mathlib.Tactic

/-! Recover the exact source partition from the two executed creation fingers, including the reverse orientation. Reusing the actual sweep avoids a second interpretation or a second traversal. -/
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

open Exchange
variable {table : CandidateTable S} {rs ts : List (Exchange.Record table T G)}
  {book : List Descriptor} {k u : ℕ}

variable {t : Tape Ptr} {x y z_ : Ptr} {col : ℝ} {incl : Bool}
open EqualityIndex.Pivot.Shared.Incremental

theorem Seek.unique (l : Seek heap t incl col x y k) (r : Seek heap t incl col x z_ u) : y=z_ := by
  induction l generalizing z_ u with
  | stop h =>
    cases r with
    | stop => rfl
    | more ok => exact (h ok).elim
  | more ok _ ih =>
    cases r with
    | stop h => exact (h ok).elim
    | more _ tail => exact ih tail

theorem Collect.unique {a b : List Ptr} (l : Collect t z_ x a) (r : Collect t z_ x b) : a=b := by
  induction l generalizing b with
  | end_ =>
    cases r with
    | end_ => rfl
    | more no => exact (no rfl).elim
  | more ne _ ih =>
    cases r with
    | end_ => exact (ne rfl).elim
    | more _ tail => exact congrArg (_::·) (ih tail)

theorem Start.exactRoot {arc : Archived table p q} {d : Descriptor}
    (win : Window heap loc arc.saved.rows (segmentOf xs arc.saved.rows))
    (build : Start heap loc (segmentOf xs arc.saved.rows) arc d k u) :
    ExactRoot heap xs (⟨p,q,.payload arc⟩ : Exchange.Record table T G) d u := by
  cases build with
  | opened edge =>
    have seq := (build_spec ((segmentOf xs arc.saved.rows).map Ptr.cell)).1
    exact ⟨.boundary edge (.fresh win seq),fun _ => trivial⟩
  | paused v same run =>
    generalize Dynamic.bank (startIndex (segmentOf xs arc.saved.rows))=fee at run
    cases run with
    | ordinary loaded bits pause index_ =>
      refine ⟨.suspended ?_,fun _ => trivial⟩
      change Ready heap (segmentOf xs arc.saved.rows) arc.saved _ _
      conv => arg 3; rw [same]
      exact .ordinary (.exits ..) index_ pause.2.2

theorem Sweep.anchored {i j : ℕ} {sites : Sites table p q}
    (run : Sweep heap loc (source heap xs) table sites (row xs (i+1)) (row xs (j+1)) book k u)
    (mem : Memory heap loc table xs)
    (start : Passed table false p.point.1 i) (stop : Passed table true p.point.1 j) :
    Anchored heap xs table (inside sites) book u := by
  induction sites generalizing i j book k u with
  | done p => cases run;exact .nil
  | step c tail ih =>
    have width := c.width
    cases c with
    | reverse =>
      cases run with
      | skip rest => exact ih rest (start.raise width.le) (stop.raise width.le)
    | forward p q arc sound lt =>
      cases run with
      | store l h gather_ build rest =>
        obtain ⟨low,high⟩ := limits arc.frame arc.valid.1 lt.le
        obtain ⟨_,low_,_⟩ := seek mem start low
        obtain ⟨_,high_,_⟩ := seek mem (stop.raise lt.le) high
        rw [l.unique low_,h.unique high_] at gather_ rest
        have got := gather_.unique (collect mem arc.saved.rows.order (by rw [count mem];exact high.1.1))
        have same := List.map_injective_iff.mpr (show Function.Injective Ptr.cell from fun _ _ h => Ptr.cell.inj h) got
        rw [same] at build
        have win : Window heap loc arc.saved.rows (segmentOf xs arc.saved.rows) := mem.slice arc.frame.backing
        exact .cons (build.exactRoot win) (ih rest (low.1.raise lt.le) high.1)

end Ordinary

end DCH.Merger.Physical.PaperReplace.Direct.Junction
