module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ArchiveBudget
public import DCH.Unified.Merger.DisjointCoreTwoPhase.GeometricInput
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open DCH.Merger Historical Overlay Set PerturbCmp Filter DisjointCore
open scoped Classical

namespace ArchiveWindow
variable {S V T : Finset Point} {H D : Finset Shortcut}
local notation "U" => discretize T H
local notation "rows" => storedRows (UpperChain T) rfl

def interiorBands (raw : List (SiteBand S T H)) :=
  (SiteBand.fuse raw).filter (fun b => !b.fringe)

/-- All fields refer to the same pass, including the patch and its price. -/
structure Plan (w : ArchiveWindow S V T H D) (csp : ℕ) where
  arr : ColumnArray (UpperChain U)
  initial : Updated T U H w.p
  raw : List (SiteBand S T H)
  pass : Pass (sharpWindows S U) w.part.live initial arr raw
  expenses : Expenses
  log : List (PhaseEvent S T H)
  tiling : SiteBand.Tiling U w.p.point.1 w.q.point.1 raw
  account : Account (sharpWindows S U) pass expenses log
  dispatch : DispatchLog (sharpWindows S U) w.p.point.1 w.q.point.1 log
  contacts : ∀ u : Point, u.1 ∈ Icc w.p.point.1 w.q.point.1 →
    ((∃ e ∈ raw.flatMap SiteBand.handles, e.point = u) ↔ u ∈ upperHull S ∧ u ∈ upperHull T)
  pieces : List (List (CertifiedPiece S T H D))
  last : ColumnArray (UpperChain T)
  lookup : ℕ
  second : StoredSecond (sharpWindows T (discretize S D)) rows w.back
    (interiorBands raw) last pieces lookup
  effort : ℕ
  core : Opposite (K:=D) rows (interiorBands raw)
  tiles : (interiorBands raw).Forall₂ (fun b ps => CertifiedPiece.Tiles b.lo b.hi ps) pieces
  costs : SecondCosts (sharpWindows T (discretize S D)) second effort
  steps : ℕ
  trace : SecondTrace (sharpWindows T (discretize S D)) rows w.back core last lookup steps
  spent : steps + core.energy = effort
  start : SiteEnd S T H
  stop : SiteEnd S T H
  forward : Sites (storedRows (UpperChain S) rfl) start stop
  reverse : Opposite (K:=D) rows forward.bands
  source : start.point = w.a.point ∧ stop.point = w.b.point
  marks : forward.selected = (w.archive.selected \ w.part.live.selected) ∪ siteOrigins raw
  survived : ∀ u ∈ T, u ∈ w.oldRight → u ∈ reverse.selections.image PointCertificate.origin
  patch : ArchivePatch w.part forward raw.length
  work : ℕ
  within : core.blocks <:+: reverse.blocks
  located : LocatedTrace w.view w.p.point w.q.point w.prior.blocks (SiteBand.fuse raw)
    core.blocks reverse.blocks work w.part.before.spans w.part.after.spans
  closed : ClosedFrom patch.old raw patch.window.live.bands
  retired : patch.old.localPart.live.records.length ≤ 26
  balanced : ∀ retireCost emitCost : ℕ,
    let view := arr.splitSites w.part.live.cuts
    let phaseWork := view.work + (view.cuts.map (fun row => SplitArray.potential row.1.keys.size)).sum +
      SplitArray.potential view.last.keys.size + expenses.rounds + expenses.visits + expenses.rayWork +
      lookup + steps + SplitArray.potential last.keys.size + work
    w.entryWork + phaseWork + retireCost * patch.old.localPart.live.records.length +
      emitCost * patch.window.live.records.length + (emitCost+1) * archivePotential S T forward.selected
        (reverse.selections.image PointCertificate.origin) forward.energy reverse.energy csp ≤
      (emitCost+1) * w.oldPotential csp +
      (emitCost+1) * ((193+9*csp)*w.view.fresh.length + 11184) + 26*retireCost + 170*emitCost

theorem plan (w : ArchiveWindow S V T H D) (csp : ℕ) (large : 125 ≤ csp) :
    Nonempty (w.Plan csp) := by
  obtain ⟨arr,limit,_,_,complete,price⟩ := w.complete csp large
  obtain ⟨initial,raw,pass,z,es,tile,account,log,eqs,pieces,last,look,second,effort,core,
    cover,paid,_,⟨steps,trace,spent⟩,a,b,fw,rev,work,lo,hi,marks,survived,patch,
    _,_,_,within,located,closed,_,_,short,_,_,balanced⟩ := complete
  refine ⟨arr,initial,raw,pass,z,es,tile,account,log,eqs,pieces,last,look,second,effort,core,
    cover,paid,steps,trace,spent,a,b,fw,rev,⟨lo,hi⟩,marks,survived,patch,work,within,located,closed,short,?_⟩
  intro i j
  have pay := balanced w.view w.fringe.edit w.fringe.shrink _ _ price i j
  have factor : fee csp w.view.fresh.length + 6*((csp+3)*w.view.fresh.length) =
      (193+9*csp)*w.view.fresh.length + 11184 := by unfold fee; ring
  rw [factor,show effort - core.energy = steps by omega] at pay
  exact pay

end ArchiveWindow

theorem TwoPhaseInput.plan {s d J G old xs I K side pivot L flip extra}
    (h : TwoPhaseInput s d J G old xs I K side pivot L flip extra) (csp : ℕ) (large : 125 ≤ csp) :
    ∃ x root caller, x.lane = d.lane ∧ WindowPartition s d x root caller xs ∧
    ∀ᶠ τ in levels, ∃ (w : GeometricWindow τ I J K G side pivot L flip x xs)
        (plan : w.model.Plan csp), w.model.view.fresh.length = L.length ∧
      ∀ u ∈ (painted τ J G).equalities \ (painted τ I K).equalities,
        ∃ e ∈ plan.raw.flatMap SiteBand.handles, e.point = u := by
  obtain ⟨x,root,caller,lane,part,geo⟩ := h.geometry
  refine ⟨x,root,caller,lane,part,?_⟩
  filter_upwards [geo] with τ w
  obtain ⟨w,_⟩ := w
  obtain ⟨plan⟩ := w.model.plan csp large
  refine ⟨w,plan,by rw [w.fresh];simp [DisjointCoreFront.packet],?_⟩
  intro u m
  apply (plan.contacts u (w.covers u m)).mpr
  have mem := m.1
  rw [Inputs.equalities_sides _ side] at mem
  exact mem

end DCH.Unified.Merger.DisjointCoreTwoPhase
