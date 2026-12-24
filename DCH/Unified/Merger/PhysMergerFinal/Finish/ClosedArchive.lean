module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ClosedPair
import Mathlib.Tactic

/-! Relabel both sides of the historical pair, using the common physical output to identify its endpoints. -/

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
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

variable {first : First a target elapsed τ}


open PhysMergerStep Overlay Border Border.Sequence
open Historical Exchange ArchiveWindow
open Launch (edited oldInner)
open DisjointCoreCreate Relabel
open SpineCore.Init SpineCore.Init.Cross
set_option maxRecDepth 16384
namespace EnclosedSpan
variable {S T V : Finset Point} {H R : Finset Shortcut} {tab : CandidateTable S}
  {l r : SiteEnd S V H} {i j : SiteEnd S T H}
  {d : Passage first s y events div initial final work}
  {us vs : List SiteData}

variable {links : Links} {ps qs ms ns : List SiteData}

private theorem wing (ps qs : List SiteData) (h : List.Forall₂ GuardLift.Same ms ns) :
    List.Forall₂ (fun z y => z = y ∨ GuardLift.Same z y)
      (ps ++ ms ++ qs) (ps ++ ns ++ qs) := by
  simp only [List.append_assoc]
  induction ps with
  | cons z _ ih => exact .cons (.inl rfl) ih
  | nil =>
    simp only [List.nil_append]
    induction h with
    | cons link _ ih => exact .cons (.inr link) ih
    | nil =>
      simp only [List.nil_append]
      induction qs with
      | nil => exact .nil
      | cons z _ ih => exact .cons (.inl rfl) ih

private theorem lift_rows {rs : List (Exchange.Record tab T H)}
    (h : List.Forall₂ (History.Corresponds τ) rs (ps ++ ms ++ qs))
    (eq : List.Forall₂ GuardLift.Same ms ns) (links : Links) :
    List.Forall₂ (History.Corresponds τ) rs ((ps ++ ns ++ qs).map (Incident.site links)) := by
  have aux {ys zs : List SiteData} {rs : List (Exchange.Record tab T H)}
      (src : List.Forall₂ (History.Corresponds τ) rs ys)
      (same : List.Forall₂ (fun z y => z = y ∨ GuardLift.Same z y) ys zs) :
      List.Forall₂ (History.Corresponds τ) rs (zs.map (Incident.site links)) := by
    induction src generalizing zs with
    | nil => cases same;exact .nil
    | @cons r z _ _ old _ ih =>
      cases same with
      | @cons _ y _ _ one rest =>
        have row : History.Corresponds τ r y := one.elim (fun e => e ▸ old) (fun a => a.transport old)
        refine .cons ⟨retag_match row.low,retag_match row.high,?_⟩ (ih rest)
        change (y.inner.map (Relabel.loc links)).map (Loc.eval τ) = _
        rw [List.map_map]
        exact row.points
  exact aux h (wing ps qs eq)

theorem relinked {ts vs' : List SiteData}
    (src : History.Pair τ S T H R (ps ++ ms ++ qs) (us ++ ts ++ vs))
    (west : List.Forall₂ GuardLift.Same ms ns)
    (east : List.Forall₂ GuardLift.Same ts vs') (links : Links) :
    Nonempty (History.Pair τ S T H R (Indexing.refresh links (ps ++ (ns ++ qs)))
      (Indexing.refresh links (us ++ (vs' ++ vs)))) := by
  rw [←List.append_assoc,←List.append_assoc]
  exact ⟨{src with
    ordinary := lift_rows src.ordinary west links
    opposite := lift_rows src.opposite east links}⟩

end EnclosedSpan

namespace Block.Assemble
variable {r₀ : Block.Frame (3+N)}
  (q : Routed r₀ y events div initial final s a elapsed work)
  (c : Records q) (ids : List ℕ) (g : Heap) (us vs : List SiteData) (rim : List Loc)
  {k : Heap}

local notation "current" => result q c ids g (Outlook.side us) (Outlook.side vs) rim

theorem pair_closed (alloc : Alloc q c k ids) (old : Boundaries job.x)
    (edit : PerturbedEdit I K b p xs J G flip) (search : Bridge.Searches job events div)
    (cut : spine job.x = us ++ (job.rows.map Prod.snd ++ vs)) (closed : ClosedFaces job) :
    ∀ᶠ t in levels, Nonempty (History.Pair t (oldInner job t) (edited job t)
      (job.x.family t b) (job.x.family t (!b))
      (History.plain current (!b)) (History.plain current b)) := by
  obtain ⟨_,_,past⟩ := job.post.slab
  filter_upwards [q.selected.passages,closed,models past.logical,CutList.edit_stationary_iff edit]
    with t runs bounds model fixed
  obtain ⟨first,d,_⟩ := runs
  obtain ⟨pair⟩ := EnclosedSpan.pair first d model ((fixed (!b)).mpr rfl) cut
    (bounds first.pass.ctx.toSlab first.pass.frontRows)
  obtain ⟨left,right⟩ := q.same_sites d edit search old
  rw [plain q c _ _ _ _ _ alloc (!b) (Outlook.outside cut (!b)),
    plain q c _ _ _ _ _ alloc b (Outlook.outside cut b)]
  simp only [Assemble.stream,fresh,plainSide,Bool.not_eq_self,ite_false,ite_true]
  exact EnclosedSpan.relinked pair left right (relabel q)

end Block.Assemble

end DCH.Unified.Merger.PhysMergerFinal.Finish
