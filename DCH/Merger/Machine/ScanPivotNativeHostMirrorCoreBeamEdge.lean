module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamOperands
import Mathlib.Tactic

/-! One physical ray test on a clipped edge. Field reads recover both homogeneous samples and the supporting slope from the stored stationary source. Neither a division nor a locator lookup is required. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Beam
open HullScan Set

variable {r : Probe} {e : Edge} {p q z : Point} {a b : HPoint} {u v x y c : ℝ}
variable {s t w : Mem}
open Shadow EqualityIndex
variable {adj : Option Point} {right : Bool}
variable {X : Finset Point} {row : SiteInput X} {node i j : ℕ}

theorem direction {h} (stored : Direct.Junction.decode h node=some (CandidateWindow.view row)) (dir : Bool) :
    ∃adj,payloadAt h node=some row.p ∧ Shadow.edge h node dir adj ∧ row.probe dir=rayOf row.p adj dir := by
  obtain ⟨p,l,r,pay,lo,hi,same⟩ := unpack stored
  have eq : row.p=p := congrArg CandidateWindow.Row.point same
  subst p
  cases dir with
  | false =>
    have slope : row.ray.toRight=r.map (edgeSlope row.p) := congrArg CandidateWindow.Row.right same
    exact ⟨r,pay,hi,by simp [SiteInput.probe,rayOf,slope]⟩
  | true =>
    have slope : row.ray.toLeft=l.map (fun q => edgeSlope q row.p) := congrArg CandidateWindow.Row.left same
    exact ⟨l,pay,lo,by cases l <;> simp [SiteInput.probe,rayOf,slope,edge_flip _ row.p]⟩

structure Held (s t : Mem) : Prop where
  heap : t.heap=s.heap
  safe : ∀j : Reg,j.val<150 → j≠143 → t.reg j=s.reg j

theorem Held.trans (a : Held s t) (b : Held t w) : Held s w :=
  ⟨b.heap.trans a.heap,fun j l ne => (b.safe j l ne).trans (a.safe j l ne)⟩

structure Input (s : Mem) (node : ℕ) : Prop where
  nil_ : s.reg 5=.nil
  zero : s.reg 19=.scalar 0
  source : s.reg 144=.ptr node

theorem Input.keep (input : Input s node) (h : Held s t) : Input t node :=
  ⟨(h.safe _ (by decide) (by decide)).trans input.nil_,(h.safe _ (by decide) (by decide)).trans input.zero,
   (h.safe _ (by decide) (by decide)).trans input.source⟩

def intersect (dir : Bool) : Code := .seq (readRay dir) (.seq collect (select dir))

theorem intersect_exec (dir : Bool) (input : Input s node)
    (stored : Direct.Junction.decode s.heap node=some (CandidateWindow.view row))
    (lo : s.reg 145=.ptr i) (hi : s.reg 146=.ptr j)
    (left : Sample s.heap i e.l) (high : Sample s.heap j e.r) (valid : e.Valid) :
    ∃t o,(intersect dir).exec s=some t ∧ Held s t ∧ Reply t o ∧ evidence (row.probe dir) e o := by
  obtain ⟨q,pay,edge_,eq⟩ := direction stored dir
  obtain ⟨u,one,h,src,k⟩ := read_ray dir pay edge_ input.source input.nil_ input.zero
  obtain ⟨a,ha,ax,ay,ad⟩ := left
  obtain ⟨b,hb,bx,by_,bd⟩ := high
  have sa : Triple u.heap i a := h ▸ (show Triple s.heap i a from ⟨ax,ay,ad⟩)
  have sb : Triple u.heap j b := h ▸ (show Triple s.heap j b from ⟨bx,by_,bd⟩)
  obtain ⟨v,two,g,ready,m⟩ := collect_exec src ((k _ (by decide) (by decide)).trans lo)
    ((k _ (by decide) (by decide)).trans hi) sa sb
  obtain ⟨t,three,ht,kept,answer⟩ := select_runs ready
  have weights : Weights (rayOf row.p q dir) e a b (measured row.p q a) (measured row.p q b) (factor row.p q) :=
    ⟨ha,hb,factor_pos _ _,measured_at _ _ _ ha,measured_at _ _ _ hb⟩
  rw [eq]
  exact ⟨t,_,by simp only [intersect,Script.exec,one,two,Option.bind_some];exact three,
    ⟨ht.trans (g.trans h),fun j l ne => (kept j l).trans ((m j l).trans (k j l ne))⟩,answer,weights.choose valid⟩

theorem intersect_cost (dir : Bool) : (intersect dir).cost≤800 := by cases dir <;> decide

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
