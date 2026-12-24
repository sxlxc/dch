module

public import DCH.Merger.Machine.ScanPivotDynamicBuilt
import Mathlib.Tactic

/-! One forward cursor over the new source packet pays for all freshly made reverse segments. Each segment deposits its two-arm layout directly in the next reverse book. -/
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

open EqualityIndex Publish Reestablish TreeSplitter
variable {table : CandidateTable S} {a b : ColumnArray (UpperChain S)}
  {segment : HeldSegment T G table} {blocks : List (HeldSegment T G table)}
  {t i j : ℕ} {x y : Point} {fetch : ReadCross} {ps : List SourcePacket}
  {cur : Cursor (UpperChain (discretize T G)) x.1}

inductive Interior (heap : Storage) (loc : Point → ℕ) (xs : List ℕ)
    (G : Finset Shortcut) (T : Finset Point) (table : CandidateTable S) (fetch : ReadCross) :
    ColumnArray (UpperChain S) → List SourcePacket → ColumnArray (UpperChain S) →
    List (HeldSegment T G table) → ℕ → List Descriptor → ℕ → ℕ → Prop
  | done (a : ColumnArray (UpperChain S)) : Interior heap loc xs G T table fetch a [] a [] 1 [] 0 0
  | forward {a b : ColumnArray (UpperChain S)} {ps : List SourcePacket} (l r : PhaseRef)
      (more : Interior heap loc xs G T table fetch a ps b out time book k u) :
    Interior heap loc xs G T table fetch a (.forward l r::ps) b out (time+4) book k u
  | reverse {b : ColumnArray (UpperChain S)} {ps : List SourcePacket} {i j : ℕ} {one two : List Descriptor} (l r : PhaseRef) (a : ColumnArray (UpperChain S)) (x y : CrossFinger)
      (left : (fetch l).ret=some x) (right : (fetch r).ret=some y)
      (cur : Cursor (UpperChain (discretize T G)) x.point.1) (prev : cur.before=x.before) (next : cur.after=x.after)
      (segment : HeldSegment T G table)
      (run : RefineSegment table x.point y.point (table.interval a x.point y.point).handle cur segment used)
      (go : Built heap loc xs a x.point y.point cur segment used one k u)
      (more : Interior heap loc xs G T table fetch (table.interval a x.point y.point).rest ps b out time two i j) :
    Interior heap loc xs G T table fetch a (.reverse (some l) (some r)::ps) b (segment::out)
      ((fetch l).time+(fetch r).time+(table.interval a x.point y.point).work+used+time+20)
      (one++two) (k+i) (u+j)

theorem interior (mem : Memory heap loc table xs)
    (run : ProcessCore G T table fetch a ps b blocks t) :
    ∃book k u,Interior heap loc xs G T table fetch a ps b blocks t book k u ∧
      Anchored heap xs table (flattened blocks) book u ∧
      k+u+10*b.keys.size≤10*a.keys.size+20068*t := by
  induction run with
  | done a => exact ⟨_,_,_,.done _,.nil,by omega⟩
  | forward l r _ ih =>
    obtain ⟨_,_,_,trace,roots,paid⟩ := ih
    exact ⟨_,_,_,.forward l r trace,roots,by omega⟩
  | reverse l r a x y left right cur prev next segment run _ ih =>
    obtain ⟨_,_,_,first,fresh,bill⟩ := built mem run
    obtain ⟨_,_,_,trace,roots,paid⟩ := ih
    exact ⟨_,_,_,.reverse l r a x y left right cur prev next segment run first trace,
      Anchored.append fresh roots,by omega⟩

theorem Interior.project {book : List Descriptor}
    (run : Interior heap loc xs G T table fetch a ps b blocks t book i j) :
    ProcessCore G T table fetch a ps b blocks t := by
  induction run with
  | done a => exact .done a
  | forward l r _ ih => exact .forward l r ih
  | reverse l r a x y left right cur prev next segment run _ _ ih =>
    exact .reverse l r a x y left right cur prev next segment run ih

end Ordinary

end DCH.Merger.Physical.PaperReplace.Direct.Junction
