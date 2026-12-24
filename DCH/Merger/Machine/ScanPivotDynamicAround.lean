module

public import DCH.Merger.Machine.ScanPivotDynamicCommon
import Mathlib.Tactic

/-! Dispatch every possible margin arrangement. The two retained descriptor reserves are disjoint from one another and from the newly formed interior. The common case reuses the same joined split that produced the search records. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical

namespace Gaps
open Ordinary Dynamic ReversePatch TreeSplitter
variable {I U : Inputs} {d : Bool} {X : Finset Point} {w : Model I d X}
  {lo hi : Point} {v : SpliceView} {handle : ℕ} {reuse : Point → Option ℕ}
  {ans : CallResult (Model U d X)} {patch : Corrections}
  {T : Finset Point} {G : Finset Shortcut} {dir : Bool} {read : GuardAccess}
  {p : Point} {m n : HeldSegment T G w.other}
  {bs out : List (HeldSegment T G ans.state.other)} {tape_ : ReversePatch.Tape}
  {f g : List Descriptor} {i j time : ℕ}
local notation "V" => (List.toFinset (Inputs.side I d))
local notation "Z" => (List.toFinset (Inputs.side U d))
local notation "C" => PointCertificate V T G
local notation "N" => PointCertificate Z T G
local notation "F" => EdgeEquality V T G
local notation "E" => EdgeEquality Z T G

variable {u t : Option (HeldSegment T G w.other)} {core : List Descriptor} {balance : ℕ}

inductive Around (w : Model I d X) (ans : CallResult (Model U d X)) (handle : ℕ)
    (v : SpliceView) (reuse : Point → Option ℕ) (patch : Corrections) :
    Option (HeldSegment T G w.other) → Option (HeldSegment T G w.other) →
    List (HeldSegment T G ans.state.other) → List (HeldSegment T G ans.state.other) →
    List Descriptor → List Descriptor → List Descriptor → List Descriptor → ℕ → Prop
  | closed {leftBook rightBook} (blocks_ : List (HeldSegment T G ans.state.other)) (center : List Descriptor) :
    Around w ans handle v reuse patch none none blocks_ blocks_ leftBook rightBook center center 0
  | lower {oldLeft blocks_ issued leftBook rightBook center prefix_ k oldRight₁}
      (run : SideStep w ans handle v reuse patch false oldLeft blocks_ leftBook prefix_ k oldRight₁) :
    Around w ans handle v reuse patch (some oldLeft) none issued (blocks_++issued) leftBook rightBook center (prefix_++center) (k+2)
  | upper {oldRight blocks_ issued leftBook rightBook center suffix_ k oldRight₂}
      (run : SideStep w ans handle v reuse patch true oldRight blocks_ rightBook suffix_ k oldRight₂) :
    Around w ans handle v reuse patch none (some oldRight) issued (issued++blocks_) leftBook rightBook center (center++suffix_) (k+2)
  | both {oldLeft oldRight front back blocks_ leftBook rightBook center prefix_ suffix_ k h oldRight₁ oldRight₂}
      (first : SideStep w ans handle v reuse patch false oldLeft front leftBook prefix_ k oldRight₁)
      (last : SideStep w ans handle v reuse patch true oldRight back rightBook suffix_ h oldRight₂) :
    Around w ans handle v reuse patch (some oldLeft) (some oldRight) blocks_ (front++(blocks_++back))
      leftBook rightBook center (prefix_++(center++suffix_)) (k+h+4)
  | joined {oldLeft oldRight blocks_ leftBook rightBook center book k oldRight₃}
      (run : CommonStep w ans handle v reuse patch oldLeft oldRight blocks_ leftBook rightBook book k oldRight₃) :
    Around w ans handle v reuse patch (some oldLeft) (some oldRight) [] blocks_ leftBook rightBook center book k

theorem one_cell (m : HeldSegment T G w.other)
    (ready : Certified w.source.heap (layout w d) w.other (flattened (some m).toList) f i) :
    Checked w.source.heap (layout w d) m.cells f i := by
  simpa only [Option.toList_some,flattened,List.flatMap_cons,List.flatMap_nil,List.append_nil] using ready

theorem attach_blocks {s : Model U d X} {left right : List (HeldSegment T G s.other)}
    (a : Certified s.source.heap (layout s d) s.other (flattened left) f i)
    (b : Certified s.source.heap (layout s d) s.other (flattened right) g j) :
    Certified s.source.heap (layout s d) s.other (flattened (left++right)) (f++g) (i+j) := by
  rw [flattened,List.flatMap_append]
  exact a.attach b

theorem around (env : LocalUpdate w ans handle v lo hi reuse patch)
    (first : Certified w.source.heap (layout w d) w.other (flattened u.toList) f i)
    (last : Certified w.source.heap (layout w d) w.other (flattened t.toList) g j)
    (middle : Certified ans.state.source.heap (layout ans.state d) ans.state.other (flattened bs) core balance)
    (plan : Borders v lo hi read u t bs out time) :
    ∃book k n,Around w ans handle v reuse patch u t bs out f g core book k ∧
      Certified ans.state.source.heap (layout ans.state d) ans.state.other (flattened out) book n ∧
      k+n≤ i+j+balance+160*v.fresh.length+110+20068*time := by
  cases plan with
  | closed => exact ⟨_,_,_,.closed _ _,middle,by omega⟩
  | lower _ hit go =>
    obtain ⟨_,_,_,l,left,bill⟩ := side_step (dir:=false) env hit (one_cell _ first) go
    exact ⟨_,_,_,.lower l,attach_blocks left middle,by omega⟩
  | upper _ hit go =>
    obtain ⟨_,_,_,r,right,bill⟩ := side_step (dir:=true) env hit (one_cell _ last) go
    exact ⟨_,_,_,.upper r,attach_blocks middle right,by omega⟩
  | both _ one two left right =>
    obtain ⟨_,_,_,l,front,billL⟩ := side_step (dir:=false) env one (one_cell _ first) left
    obtain ⟨_,_,_,r,back,billR⟩ := side_step (dir:=true) env two (one_cell _ last) right
    exact ⟨_,_,_,.both l r,attach_blocks front (attach_blocks middle back),by omega⟩
  | joined one two go =>
    obtain ⟨_,_,_,run,result,bill⟩ := common_step env one two (one_cell _ first) (one_cell _ last) go
    exact ⟨_,_,_,.joined run,result,by omega⟩

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
