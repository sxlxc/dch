module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FourHits
import Mathlib.Tactic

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
namespace FourHits
open Overlay Historical DisjointCoreCreate
open DisjointCoreCreate.Capacity (on_support_disjoint rays second_height)
open HitBalance (Edge edge slots)
open Exchange (inside Record)
open SpineCore.Seek (recorded row_of)
open GuardIndex (selected_mem)
variable {S T : Finset Point} {G K : Finset Shortcut} {τ : Params} {ss us : List SiteData}
  {x : Data} {I J : Inputs} {d : Bool}
  {e : HitBalance.Edge} {l r : Loc} {a : SiteData} {b : BoundRec}
local notation "Cert" => PointCertificate S T G

theorem line_support (lt : (l.eval τ).1 < (r.eval τ).1)
    (supported : ∀ p ∈ clippedRegion (upperClosure T) G, p.2 ≤ edgeHeight (l.eval τ) (r.eval τ) p.1)
    (same : ∀ u v, e u v → u.eval τ = l.eval τ ∧ v.eval τ = r.eval τ) :
    Support T G τ e := by
  let m := edgeSlope (l.eval τ) (r.eval τ)
  let k := (l.eval τ).2 - m*(l.eval τ).1
  have eq (y : ℝ) : edgeHeight (l.eval τ) (r.eval τ) y = m*y+k := by
    dsimp [edgeHeight,k,m];ring
  refine ⟨m,k,fun p hp => (supported p hp).trans_eq (eq _),?_⟩
  intro u v a
  rw [(same _ _ a).1,(same _ _ a).2]
  exact ⟨lt,eq⟩

theorem segment_support {u : Loc} (a : x.segment d u l r)
    (chain : (x.lane d).map (Loc.eval τ) = UpperChain T) :
    Support T G τ (x.segment d u) := by
  obtain ⟨rfl,first⟩ := a
  have step := DisjointCoreCreate.Bridge.Consecutive.eval first chain
  apply line_support step.2.2.1 (fun p hp => upperEdge_support step p hp.1)
  rintro v w ⟨rfl,pair⟩
  have second := DisjointCoreCreate.Bridge.Consecutive.eval pair chain
  exact ⟨rfl,upperVertex_x_injective second.2.1 step.2.1 (le_antisymm
    (second.2.2.2 _ step.2.1 step.2.2.1) (step.2.2.2 _ second.2.1 second.2.2.1))⟩

theorem cut_support {c : Cut} (m : c ∈ x.cuts d)
    (lt : (c.left.eval τ).1 < (c.right.eval τ).1) (T : Finset Point) :
    Support T (x.family τ d) τ c.edge := by
  let k : Shortcut := ⟨c.left.eval τ,c.right.eval τ,lt⟩
  have mem : k ∈ x.family τ d := by
    refine List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨c,m,?_⟩)
    unfold Cut.symbolic SymbolicCreate.SymShortcut.evalOption
    split
    · rfl
    exact False.elim (by rename_i h;exact h lt)
  apply line_support lt (fun _ p => (mem_clippedRegion.mp p).2 _ mem)
  rintro a b ⟨rfl,rfl⟩
  exact ⟨rfl,rfl⟩

theorem empty (ss : List SiteData) (none : ¬ ∃ u v, e u v) : hitList ss e = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i hi
  obtain ⟨_,_,_,hit⟩ := mem_hitList.mp hi
  have off (b : BoundRec) (h : b.hits e) : False := by
    obtain ⟨_,_,_,_,_,_,_,eq⟩ := h
    exact none ⟨_,_,eq⟩
  exact hit.elim (off _) (off _)

theorem bounded (legal : J.Legal) (dir : BareDirection τ J x d)
    (nd : (x.archive (!d)).Nodup) (orig : Origins τ (x.archive (!d)))
    {Q : Finset (PointCertificate (J.side (!d)).toFinset (J.side d).toFinset (x.family τ d))}
    (apart : (Q : Set (PointCertificate (J.side (!d)).toFinset (J.side d).toFinset (x.family τ d))).PairwiseDisjoint PointCertificate.interval)
    (sel : Selected τ (x.archive (!d)) Q)
    (i : HitBalance.Slot) (m : i ∈ HitBalance.slots x d) :
    (hitList (x.archive (!d)) (HitBalance.edge x d i)).length ≤ 4 := by
  by_cases exists_ : ∃ u v, HitBalance.edge x d i u v
  · refine limit apart sel nd orig ?_
    obtain ⟨a,b,hit⟩ := exists_
    cases i with
    | inl v => exact segment_support hit (dir.source.trans (legal.side_canonical d))
    | inr c =>
      have mem : c ∈ x.cuts d := by simpa [HitBalance.slots] using m
      exact cut_support mem (dir.valid _ mem) _
  rw [empty _ exists_]
  exact Nat.zero_le _

end FourHits

end DCH.Unified.Merger.PhysMergerFinal.Finish
