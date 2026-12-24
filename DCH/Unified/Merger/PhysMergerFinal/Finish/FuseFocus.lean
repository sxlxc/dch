module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseJobSide
import Mathlib.Tactic


@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical

open Historical DisjointCoreWindow
set_option maxHeartbeats 600000
variable {S T : Finset Point} {H R : Finset Shortcut}
  {ss us : List SiteData} {τ : Params} {m : MarkerGap S T H} {z : Point}

open CreateShortcuts Set Overlay GuardIndex
variable {K N : Finset Shortcut} {E F : Finset Point} {Z : Set ℝ}
  {gs : List (MarkerGap S T H)} {α β : ℝ}


variable {p q r : SiteEnd S T H} {tab : CandidateTable S} {s : Sites tab p q}

variable {V : Finset Point} {oldTab : CandidateTable V}
  {i j t y : SiteEnd S V H} {l r' : Point} {v : SpliceView}
  {all_ : Sites tab t y} {part : all_.Local i j} {prior : Opposite (K:=R) oldTab all_.bands}
  {n : ℕ} {patch : ArchivePatch part s n}

local notation "newRegion" => clippedRegion (upperClosure T) K
local notation "oldRegion" => clippedRegion (upperClosure T) H

/-- Gaps demanded by the jobs at the newly sewn rows. The descriptor for
an exterior endpoint remains outside the patch. -/
def targets (patch : ArchivePatch part s n) (eq : newRegion = oldRegion) :=
  (coreGaps patch.window.live).map (MarkerSchedule.recast eq)

theorem scheduled (h : FringeInput part prior v l r' T) (bracket : patch.Brackets l r')
    (eq : newRegion = oldRegion) : patch.runGaps eq ⊆ targets patch eq := by
  intro g hg
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp hg
  obtain ⟨hit,pos⟩ := List.mem_filter.mp mu
  obtain ⟨low,high⟩ := of_decide_eq_true pos
  have width := patch.window.live.schedule.width _ hit
  obtain ⟨before,later⟩ := h.same_wings patch bracket
  apply List.mem_map_of_mem
  rcases core_missing patch.window.live hit with start|last|core
  · have edge : patch.low.toRight ∈ patch.old.front.markerSet :=
      before ▸ patch.window.before.stop_mark
    have own := patch.low.own_schedule (Z:=∅)
    have early := (own.bounded _ (own.ends _ start).2).2
    exact (width.not_ge (early.trans (((patch.old.front.schedule.bounded _ edge).2.trans
      patch.old.left.before).trans low.1))).elim
  · have edge : patch.high.toLeft ∈ patch.old.back.markerSet :=
      later ▸ patch.window.after.first_mark
    have own := patch.high.own_schedule (Z:=∅)
    have late := (own.bounded _ (own.ends _ last).1).1
    exact (width.not_ge (((high.2.trans patch.old.right.after).trans
      (patch.old.back.schedule.bounded _ edge).1).trans late)).elim
  exact core

theorem target_order (patch : ArchivePatch part s n) (eq : newRegion = oldRegion) :
    (targets patch eq).Pairwise (fun u w => u.hi.1 ≤ w.lo.1) :=
  List.pairwise_map.mpr
    (patch.window.live.schedule.sorted.sublist (core_subset patch.window.live))

theorem target_marks (patch : ArchivePatch part s n) (eq : newRegion = oldRegion)
    (g : MarkerGap S T K) (mg : g ∈ targets patch eq) :
    g.lo ∈ s.markerSet ∧ g.hi ∈ s.markerSet ∧ ∀ z ∈ s.markerSet, z.1 ∉ g.slab := by
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mg
  exact between_marks patch.window ((core_subset _).subset mu)

theorem target_jobs (patch : ArchivePatch part s n) (eq : newRegion = oldRegion)
    (whole : Bracketed s)
    (fit : List.Forall₂ (History.Corresponds τ) (Exchange.inside patch.window.live) ss) :
    Covers τ (jobs ss) (targets patch eq) :=
  (covers_jobs _ (whole.localPart patch.window) fit).recast eq

theorem target_density (h : FringeInput part prior v l r' T) (bracket : patch.Brackets l r')
    (eq : newRegion = oldRegion) (old : Apart T K)
    (done : Restored K N (targets patch eq)) :
    SpliceView.SpacedOn T N s.markerSet (forwardZone S T N) := by
  apply done.spacing old (fun g mg => ⟨(target_marks patch eq _ mg).1,(target_marks patch eq _ mg).2.1⟩)
  intro u hu m hm w hw z hz e he um mw wz ze area left right
  have same : UpperChain (discretize T H) = UpperChain (discretize T K) :=
    chain_eq_closure (by rw [discretize_exact,discretize_exact,eq])
  have zone : Icc u.1 e.1 ⊆ forwardZone S T H := by
    unfold forwardZone
    rw [same]
    exact fun _ pos => (area pos).1
  have vert {f} (x : f ∈ ClippedChain T K) : f ∈ ClippedChain T H := by
    unfold ClippedChain
    rw [←eq]
    exact x
  by_contra miss
  have off (x) (pos : x ∈ Icc u.1 e.1) (span : x ∈ Ioo i.toRight.1 j.toLeft.1) : False := by
    rcases ((h.forward_plan patch).retain eq).covers x span (zone pos) with
      ⟨p,mp,col⟩|⟨g,mg,inside⟩
    · exact miss ⟨p,patch.marked mp,col.symm ▸ pos⟩
    exact (area pos).2 g (scheduled h bracket eq mg) inside
  exact miss (h.spaced_wings bracket (vert hu) (vert hm) (vert hw) (vert hz) (vert he)
    um mw wz ze zone left right off)

theorem target_preserves (patch : ArchivePatch part s n) (eq : newRegion = oldRegion)
    (old : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T))
    (done : Restored K N (targets patch eq)) :
    Historical.Preserves S T H N s.markerSet := by
  refine ⟨old,done.active,done.apart,?_⟩
  intro p mp pt
  rw [←eq] at pt
  exact ((done.exterior p.1 (fun g mg => (target_marks patch eq g mg).2.2 p mp)).contacts p rfl).mp pt

open Exchange

theorem of_braced (hold : Braced p q R) (s : Sites tab p q) : Bracketed s := by
  obtain ⟨e,f,x,y,rfl,rfl,strip,_⟩ := hold
  intro z mz
  have pos : z.1 ∈ Icc e.point.1 f.point.1 := s.schedule.bounded z mz
  rw [←strip.lo,←strip.hi] at pos
  exact ⟨x.l,upperVertices_subset _ x.edge.1,y.r,upperVertices_subset _ y.edge.2.1,
    x.column.1.trans_le pos.1,pos.2.trans_lt y.column.2⟩

theorem protected_origins (old : s.certs.image PointCertificate.origin = archiveOrigins τ ss)
    (keep : Historical.Preserves S T H N s.markerSet) :
    Border.ProtectedEnds τ S T H N ss := by
  refine ⟨keep.active,keep.apart,?_⟩
  intro c mem
  rw [←old] at mem
  obtain ⟨b,mb,eq⟩ := Finset.mem_image.mp mem
  have same : b = c := SiteEnd.selected.inj
    (SiteEnd.column_injective (a₁:=.selected b) (a₂:=.selected c) (congrArg Prod.fst eq))
  subst c
  constructor
  · apply keep.contacts _ _ b.leftExit
    rw [Sites.marker_fields]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ mb))
  apply keep.contacts _ _ b.rightExit
  rw [Sites.marker_fields]
  exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ mb))

theorem regular_archive (s : Sites tab p q) (hold : Braced p q R)
    (fit : List.Forall₂ (History.Corresponds τ) (Exchange.inside s) ss)
    (keep : Historical.Preserves S T H N s.markerSet)
    (density : SpliceView.SpacedOn T N s.markerSet (forwardZone S T N)) :
    Border.ProtectedEnds τ S T H N ss ∧ ArchiveSpacing τ S T N ss := by
  obtain ⟨e,f,x,y,rfl,rfl,strip,range,_⟩ := hold
  constructor
  · apply protected_origins _ keep
    rw [←names_inside]
    simp only [SiteEnd.names,List.toFinset_nil,Finset.union_empty]
    exact names_origins (fit.imp fun _ _ h => h.low)
  let arch := keep.sites s (Finset.Subset.refl _)
  have valid : Strip (keep.equality e) (keep.equality f) x y :=
    ⟨⟨strip.gp,strip.dis,keep.cuts,strip.back⟩,strip.lo,strip.hi,strip.width⟩
  refine ⟨arch.certs,arch.equalities,?_,all_crossings valid
    (fun z => range (keep.original z)) arch,?_⟩
  · rw [←names_inside]
    change (names (Exchange.inside arch) ∪ (SiteEnd.equality (keep.equality f)).names.toFinset).image
      PointCertificate.origin = _
    simp only [SiteEnd.names,List.toFinset_nil,Finset.union_empty]
    exact names_origins ((Border.cut_forward keep _ _ fit).imp fun _ _ hit => hit.low)
  rw [←Sites.marker_fields,keep.all_marks]
  exact density

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
