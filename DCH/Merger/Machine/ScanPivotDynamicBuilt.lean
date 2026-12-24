module

public import DCH.Merger.Machine.ScanPivotDynamicInclusive
import Mathlib.Tactic

/-! One newly formed reverse segment on the packet interval. The aligned scan, the inclusive slice, the actual dynamic calls, and the issued descriptors use the very same candidates. -/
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

def Built (heap : Storage) (loc : Point → ℕ) (xs : List ℕ) (a : ColumnArray (UpperChain S)) (x y : Point)
    (cur : Cursor (UpperChain (discretize T G)) x.1)
    (segment : HeldSegment T G table) (t : ℕ) (book : List Descriptor) (k n : ℕ) :=
  let part := table.interval a x y
  let chunk := segmentOf xs part.handle
  let root := startIndex chunk
  ∃arr bands setup steps m v,
    ArrayRead cur segment.a.point.1 segment.b.point.1 arr setup ∧
    RefineOrdinary (discretize T G) (.equality segment.a) (.equality segment.b)
      (.fresh part.handle) arr bands steps ∧
    KeptPayloads table bands segment.cells ∧ t=setup+steps+8 ∧
    Gather heap (source heap xs) (row xs (a.keys.past+1)) x.1 y.1
      (row xs (a.keys.first+1)) (row xs (part.rest.keys.first+1)) chunk m ∧
    Issued heap loc (discretize T G) (.equality segment.a) (.equality segment.b)
      (.fresh part.handle) arr bands chunk (vacant root) (Dynamic.bank root) book v n ∧ k=m+v

theorem built (mem : Memory heap loc table xs)
    (run : RefineSegment table x y (table.interval a x y).handle cur segment t) :
    ∃book k n,Built heap loc xs a x y cur segment t book k n ∧ Book heap xs segment.cells book n ∧
      k+n+10*(table.interval a x y).rest.keys.size≤10*a.keys.size+20068*t := by
  obtain ⟨_,_,arr,bands,setup,steps,read,job,saved,rfl⟩ := run
  let part := table.interval a x y
  let chunk := segmentOf xs part.handle
  have win : Window heap loc part.handle chunk := mem.slice rfl
  obtain ⟨m,collect_,bill⟩ := gather mem a x y
  obtain ⟨_,_,_,call,_,fee⟩ :=
    refine_arms job win (.fresh win (build_spec (chunk.map Ptr.cell)).1)
  refine ⟨_,_,_,⟨_,_,_,_,_,_,read,job,saved,rfl,collect_,call,rfl⟩,
    (call.addresses (tape:=xs) rfl trivial).keep saved,?_⟩
  change m+Dynamic.bank (startIndex chunk)+_≤_ at bill
  unfold startIndex at bill
  omega

end Ordinary

end DCH.Merger.Physical.PaperReplace.Direct.Junction
