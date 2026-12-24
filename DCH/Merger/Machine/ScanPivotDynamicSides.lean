module

public import DCH.Merger.Machine.ScanPivotDynamicFlanks
import Mathlib.Tactic

/-! An opening at exactly one endpoint. The old neighbor comes from the same ranked reverse list. It funds the outward anchor and its previously open tower funds the extension. -/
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

structure LocalUpdate (w : Model I d X) (ans : CallResult (Model U d X)) (handle : ℕ)
    (v : SpliceView) (lo hi : Point) (reuse : Point → Option ℕ) (patch : Corrections) : Prop where
  edit : v.Valid V Z
  left : v.leftEnd=some lo
  right : v.rightEnd=some hi
  prior : w.Valid
  after : ans.state.Valid
  splice : ∃l h,CandidateRead.Delivered w handle l v.old h v.fresh reuse ans
  cache : Reflects w v.old ans.state patch
  frame : AddressFrame w v.old ans.state

inductive SideStep (w : Model I d X) (ans : CallResult (Model U d X)) (handle : ℕ)
    (v : SpliceView) (reuse : Point → Option ℕ) (patch : Corrections) :
    Bool → HeldSegment T G w.other → List (HeldSegment T G ans.state.other) →
    List Descriptor → List Descriptor → ℕ → ℕ → Prop
  | left {a b : F} {c e : E} {u : C} {z : N}
      {before : HeldSites w.other (.equality a) (.equality b)}
      {head : HeldSites w.other (.equality a) (.selected u)}
      {old : Archived w.other (.selected u) (.equality b)}
      {front : HeldSites ans.state.other (.equality e) (.selected z)}
      {core : HeldSites ans.state.other (.selected z) (.equality c)}
      {base first second x y s t r} {root : Ordinary.Index}
      (piece : before.LastOpen head old)
      (wing : WingStep patch w ans.state false head front base x first s y)
      (more : Enlarged w ans handle v reuse false old.saved.rows c.point.1 root.tree core second t r) :
    SideStep w ans handle v reuse patch false ⟨a,b,before⟩ [⟨e,c,front.append core⟩]
      (base++[.ordinary root]) (first++second) (s+t+3) (y+r)
  | right {a b : F} {c e : E} {u : C} {z : N}
      {before : HeldSites w.other (.equality a) (.equality b)}
      {tail : HeldSites w.other (.selected u) (.equality b)}
      {old : Archived w.other (.equality a) (.selected u)}
      {back : HeldSites ans.state.other (.selected z) (.equality e)}
      {core : HeldSites ans.state.other (.equality c) (.selected z)}
      {base first second x y s t r} {root : Ordinary.Index}
      (piece : before.FirstOpen tail old)
      (wing : WingStep patch w ans.state true tail back base x second s y)
      (more : Enlarged w ans handle v reuse true old.saved.rows c.point.1 root.tree core first t r) :
    SideStep w ans handle v reuse patch true ⟨a,b,before⟩ [⟨c,e,core.append back⟩]
      (.ordinary root::base) (first++second) (s+t+3) (r+y)

theorem side_step (env : LocalUpdate w ans handle v lo hi reuse patch)
    (inside : if dir then m.a.point.1∈Set.Ioo v.old.1 hi.1 else m.b.point.1∈Set.Ioo lo.1 v.old.1)
    (before : Checked w.source.heap (layout w d) m.cells f i)
    (log : Spine.SideOutput v read dir m p bs time tape_) :
    ∃book k u,SideStep w ans handle v reuse patch dir m bs f book k u ∧
      Certified ans.state.source.heap (layout ans.state d) ans.state.other (flattened bs) book u ∧
      k+u≤ i+13*v.fresh.length+10+20068*time := by
  obtain ⟨_,_,splice⟩ := env.splice
  have wing (d' : Bool) : ReverseWing v V Z lo hi d' := ⟨env.edit,env.left,env.right⟩
  cases log with
  | @left a b c e u z held head old piece same kept walk side inside_ emitted cur loaded front core go extend_ =>
    have hit : b.point.1∈Set.Ioo lo.1 v.old.1 := inside
    have h : u.origin.1<b.point.1 := old.valid.2.1.1
    have safe := env.edit.left_target_covers env.left u.rays.vertex (h.trans hit.2)
    obtain ⟨_,root,_,base,rfl,seq,fee⟩ := before.last piece
    obtain ⟨_,_,_,ran,first,bill⟩ := wing_step (w:=w) (z:=ans.state) (old:=head) (ready:=front) (wing false) env.prior env.after env.frame env.cache
      (head.order.trans safe) safe rfl rfl base go
    have gap := old_past env.edit env.left env.right hit old.frame old.valid.1 h.le
    obtain ⟨_,_,_,grew,second,charge⟩ := enlarge (dir:=false) env.edit env.left gap env.prior env.after
      splice old.frame.backing seq extend_
    refine ⟨_,_,_,.left (root:=root) piece ran grew,?_,by omega⟩
    simpa only [flattened,List.flatMap_cons,List.flatMap_nil,List.append_nil] using paste first second
  | @right a b c e u z held tail old piece same kept walk side inside_ emitted cur loaded back core go extend_ =>
    have hit : a.point.1∈Set.Ioo v.old.1 hi.1 := inside
    have h : a.point.1<u.origin.1 := old.valid.2.1.1
    have safe := env.edit.right_target_covers env.right u.rays.vertex (hit.1.trans h)
    obtain ⟨root,_,_,base,rfl,seq,fee⟩ := before.first piece
    obtain ⟨_,_,_,ran,second,bill⟩ := wing_step (w:=w) (z:=ans.state) (old:=tail) (ready:=back) (wing true) env.prior env.after env.frame env.cache
      safe (safe.trans tail.order) rfl rfl base go
    have gap := old_first env.edit env.left env.right hit old.frame old.valid.1 h.le
    obtain ⟨_,_,_,grew,first,charge⟩ := enlarge (dir:=true) env.edit env.left gap env.prior env.after
      splice old.frame.backing seq extend_
    refine ⟨_,_,_,.right (root:=root) piece ran grew,?_,by omega⟩
    simpa only [flattened,List.flatMap_cons,List.flatMap_nil,List.append_nil] using paste first second

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
