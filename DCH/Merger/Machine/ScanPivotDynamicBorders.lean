module

public import DCH.Merger.Machine.ScanPivotDynamicSurround
public import DCH.Merger.SearchSpineOutput
import Mathlib.Tactic

/-! Identify the exact old margins of each actual output call, including a double opening with two adjacent guard links. Only their exterior neighbor coordinates enter the frame. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open OracleArray Overlay Historical
open scoped Classical

namespace Gaps
open GuardIndex
variable {S T V : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S}
  {source : CandidateTable V} {dest : CandidateTable T} {lo hi : Point} {v : SpliceView}
  {a b p q : SiteEnd S V G} {hist : Sites table a b} {part : hist.Local p q}
  {old : Opposite (K:=K) source hist.bands}
  {m n : HeldSegment S K source} {result next : List (HeldSegment S K dest)}
local notation "Segment" => HeldSegment S K source
open ReversePatch
variable {u z : Option (HeldSegment S K source)} {read : GuardAccess}
  {core : List (HeldSegment S K dest)} {amount : ℕ}
  {low high : Option Point} {tape : Tape}
local notation "Prior" => HeldSegment S K source
local notation "Block" => HeldSegment S K dest

inductive Borders (v : SpliceView) (lo hi : Point) (read : GuardAccess) :
    Option Prior → Option Prior → List Block → List Block → ℕ → Prop
  | closed (inner : List Block) : Borders v lo hi read none none inner inner 26
  | lower {m : Prior} {out : List Block} {hit t rows} (inner : List Block)
      (left : m.b.point.1∈Set.Ioo lo.1 v.old.1)
      (go : Spine.SideOutput v read false m hit out t rows) :
    Borders v lo hi read (some m) none inner (out++inner) (26+t)
  | upper {n : Prior} {out : List Block} {hit t rows} (inner : List Block)
      (right : n.a.point.1∈Set.Ioo v.old.1 hi.1)
      (go : Spine.SideOutput v read true n hit out t rows) :
    Borders v lo hi read none (some n) inner (inner++out) (26+t)
  | both {m n : Prior} {front back : List Block} {x y i j fr br} (inner : List Block)
      (left : m.b.point.1∈Set.Ioo lo.1 v.old.1) (right : n.a.point.1∈Set.Ioo v.old.1 hi.1)
      (first : Spine.SideOutput v read false m x front i fr)
      (last : Spine.SideOutput v read true n y back j br) :
    Borders v lo hi read (some m) (some n) inner (front++(inner++back)) (26+i+j)
  | joined {m n : Prior} {out : List Block} {t rows}
      (left : m.b.point.1∈Set.Ioo lo.1 v.old.1) (right : n.a.point.1∈Set.Ioo v.old.1 hi.1)
      (go : Spine.JointOutput v read m n out t rows) :
    Borders v lo hi read (some m) (some n) [] out (26+t)

theorem borders (fr : FringeInput part old v lo hi T)
    (output : Spine.Output v read p.point q.point old.blocks low high core result amount tape) :
    ∃u z,Left v p.point old.blocks u ∧ Right v q.point old.blocks z ∧
      Borders v lo hi read u z core result amount := by
  have lower {m : Prior} (on_ : inward v false p.point=true) (key : m.b.point=p.point) :
      m.b.point.1∈Set.Ioo lo.1 v.old.1 := by
    rw [key]
    exact ⟨by simpa [inward,fr.left] using on_,fr.first.bound (fr.edit.old_left_link fr.left).2.2.1⟩
  have upper {n : Prior} (on_ : inward v true q.point=true) (key : n.a.point=q.point) :
      n.a.point.1∈Set.Ioo v.old.1 hi.1 := by
    rw [key]
    exact ⟨neg_lt_neg_iff.mp (fr.last.bound (neg_lt_neg (fr.edit.old_right_link fr.right).2.2.1)),
      by simpa [inward,fr.right] using on_⟩
  cases output with
  | closed core l r => exact ⟨_,_,.closed l,.closed r,.closed _⟩
  | left core l r mem key go =>
    exact ⟨_,_,.opened l mem key,.closed r,.lower core (lower l key) go⟩
  | right core l r mem key go =>
    exact ⟨_,_,.closed l,.opened r mem key,.upper core (upper r key) go⟩
  | both core l r ml mr kl kr first last =>
    exact ⟨_,_,.opened l ml kl,.opened r mr kr,.both core (lower l kl) (upper r kr) first last⟩
  | joined l r ml mr kl kr go =>
    exact ⟨_,_,.opened l ml kl,.opened r mr kr,.joined (lower l kl) (upper r kr) go⟩

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
