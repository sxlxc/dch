module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ContactCosts
import Mathlib.Tactic

/-! Both halves of a contact scan visit uncut vertices only when those
vertices survive on the clipped chain. Their combined edited-side charge
is shared with the disjoint normal ray intervals. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open Start.Bridge (Taken Searches sorting)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}

open Start.Refinement (preparation prepareRate extras)
open Start.Launch (oldInner oldOuter edited)
open ColumnRay Historical MergerCharges
open Mixed.Sweep (Wide)

variable {first : First a target elapsed τ}

open DCH.Merger.Physical BridgeCode
open PhysMergerStep Fusion Overlay
open DisjointCoreWindow.History

namespace Traversal
open Set Overlay Refresh
variable {S T U V : Finset Point} {H L : Finset Shortcut} {l r : ℝ}
  {W : EdgeWindows S (discretize T H)} {es : List (PhaseEvent S T H)}
  {rs : List (Refine.Report S T H)}
  {bs : List (SiteBand S V L)} {plans : List (Parcel S T H)}

def visible (e : PhaseEvent S T H) :=
  openColumns (UpperChain (discretize T H)) e.low e.high

theorem visible_sum (first : First a target elapsed τ) :
    ((first.reports.flatMap Prod.snd).map visible).sum ≤ 6*xs.length+50 := by
  let fr := first.pass.ctx.fr
  let history := Reverse.history first
  have log := history.fragments.dispatch history.repaired.geometry.roofSite
  have span := (Sites.choice_size first.pass.ctx.w.faces.part fr.edit fr.left fr.right
    fr.first fr.last (Finset.union_comm (oldInner job τ) (oldOuter job τ) ▸ fr.oldGP) fr.oldDis.symm fr.cuts fr.shrink
    fr.owners fr.owned fr.separate fr.apart fr.spaced).2
  rw [first.pass.ctx.fresh] at span
  simp only [DisjointCoreFront.packet,List.length_map] at span
  unfold visible
  apply le_trans _ span
  have each := PhaseEvent.sum_swept history.events
    (UpperChain (discretize (edited job τ) (Launch.family job τ))) false log.apart
  simp only [Bool.false_eq_true,↓reduceIte] at each
  apply le_trans each.le
  apply List.countP_mono_left
  simp only [decide_eq_true_eq]
  rintro v _ ⟨e,m,_,a,b⟩
  exact ⟨(log.extent e m).1.trans_lt a,b.trans_le (log.extent e m).2⟩

theorem raw_visible {z : Point} (mem : z ∈ upperVertices T)
    (cuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T))
    (model : RoofSite S T (discretize T H) H l r)
    (m : z.1 ∈ Icc l r)
    (above : roof (UpperChain (discretize T H)) z.1 < roof (UpperChain S) z.1) :
    z ∈ upperVertices (discretize T H) := by
  have under := Contact.raw_polarity cuts model m above
  have top := RoofSite.vertex_height mem
  have old : z ∈ upperClosure S :=
    closure_iff_roof.mpr ⟨model.innerSpan _ m,top.le.trans under.le⟩
  unfold upperVertices
  rw [model.clipped]
  exact ⟨(clipped_classification cuts old).1.mpr mem.1,fun _ ha _ hb seg =>
    mem.2 (mem_clippedRegion.mp ha).1 (mem_clippedRegion.mp hb).1 seg⟩

theorem bounds {east : Bool} {x y a b : ℝ}
    (range : ∀ z, Contact.axis east x < Contact.axis east z →
      Contact.axis east z < Contact.axis east y → z ∈ Ioo a b)
    (keep : ∀ v ∈ upperVertices T, v.1 ∈ Ioo a b → v ∈ upperVertices U) :
    (Contact.between east T x y).card ≤ openColumns (UpperChain U) a b := by
  rw [openColumns,List.countP_eq_length_filter]
  apply le_trans _ (List.toFinset_card_le _)
  apply Finset.card_le_card
  intro z m
  obtain ⟨mem,f,g⟩ := Finset.mem_filter.mp m
  have hz := range z.1 f g
  exact List.mem_toFinset.mpr (List.mem_filter.mpr
    ⟨mem_upperChain.mpr (keep z (mem_vertexFinset.mp mem) hz),decide_eq_true hz⟩)

theorem directed {east : Bool} {x : ℝ}
    (a b : EdgeEquality S T H)
    (cuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T))
    (model : RoofSite S T (discretize T H) H l r)
    (extent : l ≤ a.point.1 ∧ b.point.1 ≤ r)
    (middle : a.point.1 ≤ x ∧ x ≤ b.point.1)
    (sign : ∀ y ∈ Ioo a.point.1 b.point.1,
      roof (UpperChain (discretize T H)) y < roof (UpperChain S) y) :
    Contact.Limit east S T x (if east then b else a).point.1 ≤
      Contact.charge east * (openColumns (UpperChain S) a.point.1 b.point.1 +
        openColumns (UpperChain (discretize T H)) a.point.1 b.point.1 + 1) := by
  have range : ∀ y, Contact.axis east x < Contact.axis east y →
      Contact.axis east y < Contact.axis east (if east then b else a).point.1 →
      y ∈ Ioo a.point.1 b.point.1 := by
    cases east <;> simp only [Contact.axis,neg_lt_neg_iff,Bool.false_eq_true,↓reduceIte] <;>
      intro y lo hi
    · exact ⟨hi,lo.trans_le middle.2⟩
    exact ⟨middle.1.trans_lt lo,hi⟩
  apply Nat.mul_le_mul_left
  refine Nat.add_le_add_right (Nat.add_le_add (bounds range (fun _ mem _ => mem))
    (bounds range ?_)) _
  intro z mem loc
  exact raw_visible mem cuts model
    ⟨extent.1.trans loc.1.le,loc.2.le.trans extent.2⟩ (sign z.1 loc)

def pairRate := Contact.charge false + Contact.charge true

theorem pair {x y : ℝ} {v : SiteInput S} {a b : EdgeEquality S T H}
    (cuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T))
    (model : RoofSite S T (discretize T H) H l r)
    (log : DispatchLog W l r es) (mem : PhaseEvent.inverted x y v a b ∈ es) :
    Contact.cost a b v.p ≤ 31 + pairRate *
      (inner (.inverted x y v a b) + visible (.inverted x y v a b) + 1) := by
  have hit := log.realized _ mem
  have sum := Nat.add_le_add
    (directed (east:=false) (x:=v.p.1) a b cuts model (log.extent _ mem)
      ⟨hit.left.2.le,hit.right.1.le⟩ hit.polarity)
    (directed (east:=true) (x:=v.p.1) a b cuts model (log.extent _ mem)
      ⟨hit.left.2.le,hit.right.1.le⟩ hit.polarity)
  unfold pairRate
  rw [Nat.add_mul]
  simp only [inner,PhaseEvent.innerCharge,visible,PhaseEvent.low,PhaseEvent.high,
    Contact.cost,Contact.Cost] at *
  omega

end Traversal


end DCH.Unified.Merger.PhysMergerFinal.Finish
