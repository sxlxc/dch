module

public import DCH.Merger.Machine.ScanPivotDynamicSides
import Mathlib.Tactic

/-! When the two inward guards belong to a common new streak, both anchor repairs and the new joined search are charged. The emitted list contains all retained and new records in tape order. -/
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

inductive CommonStep (w : Model I d X) (ans : CallResult (Model U d X)) (handle : ℕ)
    (v : SpliceView) (reuse : Point → Option ℕ) (patch : Corrections) :
    HeldSegment T G w.other → HeldSegment T G w.other → List (HeldSegment T G ans.state.other) →
    List Descriptor → List Descriptor → List Descriptor → ℕ → ℕ → Prop
  | join {a b c h : F} {s t : E} {l r : C} {u y : N}
      {first : HeldSites w.other (.equality a) (.equality b)}
      {second : HeldSites w.other (.equality c) (.equality h)}
      {head : HeldSites w.other (.equality a) (.selected l)}
      {tail : HeldSites w.other (.selected r) (.equality h)}
      {low : Archived w.other (.selected l) (.equality b)}
      {high : Archived w.other (.equality c) (.selected r)}
      {front : HeldSites ans.state.other (.equality s) (.selected u)}
      {core : HeldSites ans.state.other (.selected u) (.selected y)}
      {back : HeldSites ans.state.other (.selected y) (.equality t)}
      {base pre mid post rest x x' y' z' a' b' m' n'} {i j : Ordinary.Index}
      (one : first.LastOpen head low) (two : second.FirstOpen tail high)
      (left : WingStep patch w ans.state false head front base x pre a' x')
      (right : WingStep patch w ans.state true tail back rest y' post b' z')
      (new_ : StartedGap w ans handle v reuse low high i.tree j.tree core mid m' n') :
    CommonStep w ans handle v reuse patch ⟨a,b,first⟩ ⟨c,h,second⟩
      [⟨s,t,front.append (core.append back)⟩] (base++[.ordinary i]) (.ordinary j::rest)
      (pre++(mid++post)) (a'+b'+m'+6) (x'+(n'+z'))

theorem common_step (env : LocalUpdate w ans handle v lo hi reuse patch)
    (lh : m.b.point.1∈Set.Ioo lo.1 v.old.1)
    (rh : n.a.point.1∈Set.Ioo v.old.1 hi.1)
    (before : Checked w.source.heap (layout w d) m.cells f i)
    (later : Checked w.source.heap (layout w d) n.cells g j)
    (log : Spine.JointOutput v read m n bs time tape_) :
    ∃book k u,CommonStep w ans handle v reuse patch m n bs f g book k u ∧
      Certified ans.state.source.heap (layout ans.state d) ans.state.other (flattened bs) book u ∧
      k+u≤ i+j+160*v.fresh.length+110+20068*time := by
  obtain ⟨_,_,splice⟩ := env.splice
  have wing (d' : Bool) : ReverseWing v V Z lo hi d' := ⟨env.edit,env.left,env.right⟩
  cases log with
  | @join a b c h l r u y s t first second head tail low high one two sameL sameR keptL keptR
      _ _ _ _ _ _ _ _ _ _ _ front core back goL goR go =>
    have hitL : b.point.1∈Set.Ioo lo.1 v.old.1 := lh
    have hitR : c.point.1∈Set.Ioo v.old.1 hi.1 := rh
    have le : l.origin.1<b.point.1 := low.valid.2.1.1
    have ge : c.point.1<r.origin.1 := high.valid.2.1.1
    have safeL := env.edit.left_target_covers env.left l.rays.vertex (le.trans hitL.2)
    have safeR := env.edit.right_target_covers env.right r.rays.vertex (hitR.1.trans ge)
    obtain ⟨_,rootL,_,base,rfl,seqL,feeL⟩ := before.last one
    obtain ⟨rootR,_,_,rest,rfl,seqR,feeR⟩ := later.first two
    obtain ⟨_,_,_,ranL,pre,billL⟩ := wing_step (w:=w) (z:=ans.state) (old:=head) (ready:=front) (wing false) env.prior env.after env.frame env.cache
      (head.order.trans safeL) safeL rfl rfl base goL
    obtain ⟨_,_,_,ranR,post,billR⟩ := wing_step (w:=w) (z:=ans.state) (old:=tail) (ready:=back) (wing true) env.prior env.after env.frame env.cache
      safeR (safeR.trans tail.order) rfl rfl rest goR
    obtain ⟨_,_,_,formed,mid,bill⟩ := start_gap env.edit env.left env.right hitL hitR
      env.prior env.after splice seqL seqR go
    refine ⟨_,_,_,.join (i:=rootL) (j:=rootR) one two ranL ranR formed,?_,by omega⟩
    simpa only [flattened,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
      paste pre (paste mid post)

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
