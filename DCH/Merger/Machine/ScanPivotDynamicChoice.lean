module

public import DCH.Merger.Machine.ScanPivotDynamicCore
import Mathlib.Tactic

/-! Recover both old roots automatically in DoubleRead. The outside archives retain their own budgets for the two anchor actions, while the edited gap receives the exact inserted addresses, physically executed split and a new anchored archive. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


namespace Gaps
open Dynamic TreeSplitter Reestablish BridgeCode.Capture

variable {I U : Inputs} {d : Bool} {X : Finset Point} {w : Model I d X}
  {lo hi lower upper : Point} {v : SpliceView} {handle csp : ℕ} {reuse : Point → Option ℕ}
  {ans : CallResult (Model U d X)}
  {T : Finset Point} {G : Finset Shortcut}
  {a b : PointCertificate (I.side d).toFinset T G} {e g : EdgeEquality (I.side d).toFinset T G}
  {L : Archived w.other (.selected a) (.equality e)}
  {R : Archived w.other (.equality g) (.selected b)}
  {p q : PointCertificate (U.side d).toFinset T G} {x : ℝ} {finger : Cursor (UpperChain (discretize T G)) x}
  {ready : HeldSites ans.state.other (.selected p) (.selected q)} {time : ℕ}
  {l r : Tower Ptr 0}

open Ordinary

inductive Chosen (w : Model I d X) (ans : CallResult (Model U d X))
    (v : SpliceView) (reuse : Point → Option ℕ) :
    HeldSegment T G w.other → HeldSegment T G w.other → List (HeldSegment T G ans.state.other) →
    List Descriptor → List Descriptor → ℕ → ℕ → Prop
  | join {a b c f : EdgeEquality (I.side d).toFinset T G}
      {i j : PointCertificate (I.side d).toFinset T G}
      {p q : PointCertificate (U.side d).toFinset T G}
      {s t : EdgeEquality (U.side d).toFinset T G}
      {left : HeldSites w.other (.equality a) (.equality b)}
      {right : HeldSites w.other (.equality c) (.equality f)}
      {head : HeldSites w.other (.equality a) (.selected i)}
      {tail : HeldSites w.other (.selected j) (.equality f)}
      {low : Archived w.other (.selected i) (.equality b)}
      {high : Archived w.other (.equality c) (.selected j)}
      {front : HeldSites ans.state.other (.equality s) (.selected p)}
      {new_ : HeldSites ans.state.other (.selected p) (.selected q)}
      {back : HeldSites ans.state.other (.selected q) (.equality t)}
      {l r : Ordinary.Index} {pre post m n book k u}
      {x : Cursor (UpperChain (discretize T G)) i.origin.1}
      {y : Cursor (UpperChain (discretize T G)) j.origin.1}
      {f₁ f₂ time}
      (one : left.LastOpen head low) (two : right.FirstOpen tail high)
      (old₁ : Book w.source.heap (layout w d) head pre m)
      (old₂ : Book w.source.heap (layout w d) tail post n)
      (side₁ : WingRead v x false head front f₁)
      (side₂ : WingRead v y true tail back f₂)
      (inner : JoinRead v low high x new_ time)
      (paid : Core w ans (w.loc v.old) v reuse low high l.tree r.tree new_ book k u)
      (kept : Book ans.state.source.heap (layout ans.state d) new_ book u) :
    Chosen w ans v reuse ⟨a,b,left⟩ ⟨c,f,right⟩ [⟨s,t,front.append (new_.append back)⟩]
      (pre++[.ordinary l]) (.ordinary r::post) (k+2) (m+u+n)

variable {before after_ : HeldSegment T G w.other}
  {out : List (HeldSegment T G ans.state.other)} {access : GuardAccess}
  {pre post : List Descriptor} {m n : ℕ}

theorem chosen (step : w.Step (w.loc v.old) v.fresh reuse csp ans)
    (prior : w.Valid) (after : ans.state.Valid) (legal : LegalReplace I d v.old v.fresh)
    (gone : v.old∉v.fresh)
    (edit : v.Valid (I.side d).toFinset (U.side d).toFinset)
    (left : v.leftEnd=some lo) (right : v.rightEnd=some hi)
    (low : before.b.point.1∈Set.Ioo lo.1 v.old.1)
    (high : after_.a.point.1∈Set.Ioo v.old.1 hi.1)
    (old₁ : Book w.source.heap (layout w d) before.cells pre m)
    (old₂ : Book w.source.heap (layout w d) after_.cells post n)
    (logged : DoubleRead v access before after_ out time) :
    ∃k u,Chosen w ans v reuse before after_ out pre post k u ∧
      k+u≤m+n+160*v.fresh.length+106+20068*time := by
  cases logged with
  | join l r head tail a b one two first last keepL keepR lower upper front new_ back side₁ side₂ inner =>
    obtain ⟨_,z,_,front_,rfl,seqL,feeL⟩ := old₁.last one
    obtain ⟨y,_,_,back_,rfl,seqR,feeR⟩ := old₂.first two
    obtain ⟨_,_,_,run_,_,kept,cost⟩ :=
      run step prior after legal gone edit left right low high seqL seqR inner
    exact ⟨_,_,.join (l:=z) (r:=y) one two front_ back_ side₁ side₂ inner run_ kept,by omega⟩

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
