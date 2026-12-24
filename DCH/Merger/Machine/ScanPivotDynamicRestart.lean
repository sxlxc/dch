module

public import DCH.Merger.Machine.ScanPivotDynamicArmed
public import DCH.Merger.Machine.ScanPivotDynamicRepeatQuery
import Mathlib.Tactic

/-! A retained gap has its own physical partition before activation. The cache determines its remaining special-query and digit accounts. Its initial fingers come from this descriptor on every resumed invocation. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


namespace Gaps
open Ordinary Dynamic TreeSplitter

variable {S T : Finset Point} {G : Finset Shortcut} {heap : Storage} {xs : List ℕ}
  {k : ℕ} {record : Descriptor} {s : PayloadState S} {ys : List ℝ}
  {j : SplitterJoin.Closed ys}

theorem restart (state : Ready heap xs s record k)
    (valid : Strong record (.gap ys (.joined j))) :
    ∃(z : Joined Ptr) (n a b : ℕ) (h : Header),record=.joined z (header z).1 (.new n a b h) ∧
      z.rows=xs.map Ptr.cell ∧ z.start=j.blocks.left.size ∧ z.stop=j.stop ∧
      64*(z.stop-z.start)+28+z.saved=k := by
  obtain ⟨j',z,n,a,b,h,closed,mode,left,right⟩ := valid
  obtain rfl := TreeSplitter.Closed.joined.inj closed
  refine ⟨z,n,a,b,h,mode,?_⟩
  cases state with
  | ordinary => contradiction
  | @joined y i l start field _ mounted =>
    obtain ⟨same,_,kind⟩ := Descriptor.joined.inj mode
    subst y
    cases start with
    | false => contradiction
    | true =>
      exact ⟨mounted.rows,left,right,by rw [mounted.left,mounted.right];rfl⟩

open Reestablish
variable {table : CandidateTable S}

inductive AnchorStep (patch : Corrections) (heap : Storage) (loc : Point → ℕ) (layout_ : List ℕ)
    (table : CandidateTable S) (record : Descriptor) (before : ℕ) :
    {p q : SiteEnd S T G} → HeldSites table p q → List Descriptor → ℕ → ℕ → Prop
  | ordinary {p q : SiteEnd S T G} {sites : HeldSites table p q}
      {arr bands replace_ m book work after} {s : PayloadState S}
      (mode : replace_=record ∨ ∃root,record=.ordinary root ∧ replace_=vacant root.tree)
      (reserve : m≤before)
      (query : InitialQuery patch heap loc (discretize T G) p q s arr bands
        (segmentOf layout_ s.rows) replace_ m book work after)
      (save : KeptPayloads table bands sites) :
    AnchorStep patch heap loc layout_ table record before sites book work after
  | special {p q : PointCertificate S T G} {sites : HeldSites table (.selected p) (.selected q)}
      {arr book work after n a b h} {z : Joined Ptr} {full : Slice (SiteInput S)}
      (mode : record=.joined z (header z).1 (.new n a b h))
      (query : Again heap loc (segmentOf layout_ full) p q z table arr sites book work after) :
    AnchorStep patch heap loc layout_ table record before sites book work after

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
