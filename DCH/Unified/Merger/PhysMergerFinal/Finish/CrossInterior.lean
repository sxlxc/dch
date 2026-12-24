module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CrossOutside
import Mathlib.Tactic

/-! Every emitted divider lies inside the region of the edit, including either boundary of the slab. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open DCH.Unified.JoinDelete
open Fusion
open Start
open Start.Reverse (Entry Sheet Links Fits EventAt)
open Start.Launch (oldInner edited family)
open CertRefine.Seed (Contains)
open GuardWindowBridge Schedule DisjointCoreBack
open FingerTree24Mut (Step)
open Contact (firstNode lastNode far separator divider)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000


open Start.Ticket Set
namespace CrossingRange
variable {S V T U W : Finset Point} {H : Finset Shortcut} {l r : ℝ}
  {bs : List (SiteBand S T H)} {z : Point} {view : SpliceView}

theorem emitted {prior : List (SiteBand S V H)}
    (old : Second.Geometry S V U H l r) (before : SiteBand.Tiling U l r prior)
    (good : ∀ a ∈ prior, Plain a)
    (lost : ∀ d (e : EdgeEquality S V H), (d,e) ∈ prior.reverse.flatMap ends →
      e.point ∉ upperClosure T)
    (edit : view.Valid V T)
    (fresh : Second.Geometry S T W H l r) (after : SiteBand.Tiling W l r bs)
    {d : Bool} {e : EdgeEquality S T H} (mem : (d,e) ∈ bs.reverse.flatMap ends) :
    ¬view.Outside e.point.1 := by
  intro off
  have current : e.point ∈ upperHull T := (front_unchanged fresh.cuts e.inner).mp e.facing
  have same : e.point ∈ upperHull V ↔ e.point ∈ upperHull T := by
    simpa [clippedRegion,upperHull] using (edit.outside_clipped ∅ (p:=e.point) off).2.2
  have none : ¬∃ j : Bool × EdgeEquality S V H,
      j ∈ prior.reverse.flatMap ends ∧ j.2.point = e.point := by
    rintro ⟨⟨i,p⟩,m,eq⟩
    have in_ : e.point ∈ upperClosure T := (isClosed_upperClosure _).closure_eq ▸ current.1
    exact lost i p m (eq.symm ▸ in_)
  have normal_ := normal old before good (z:=e.point) ⟨e.front,same.mpr current⟩ none
  obtain ⟨a,ma,m⟩ := List.mem_flatMap.mp mem
  obtain ⟨ok,lo,width,hi⟩ := after.restrictions _ (List.mem_reverse.mp ma)
  have rev := (within m ok width).2
  have eq : e.point.1 = a.lo ∨ e.point.1 = a.hi := by
    cases a with
    | ordinary => contradiction
    | reversed x y =>
      rcases List.mem_append.mp m with high|low
      · cases y with
        | cut => contradiction
        | equality => cases List.mem_singleton.mp high; exact .inr rfl
      cases x with
      | cut => contradiction
      | equality => cases List.mem_singleton.mp low;exact .inl rfl
  rcases eq with eq|eq
  · have l₀ := lo.trans_eq eq.symm
    have r₀ := eq.trans_lt width
    obtain ⟨v,mv,left,right⟩ := (nearby before).2 ⟨l₀,r₀.trans_le hi⟩
    obtain ⟨u,⟨west,east⟩,out⟩ := near_east off (lt_min r₀ right)
    obtain ⟨east₁,east₂⟩ := lt_min_iff.mp east
    exact (rev u ⟨eq.symm.trans_lt west,east₁⟩).not_ge
      (stays edit old.roofSite fresh.roofSite ⟨l₀.trans west.le,east₁.le.trans hi⟩ out
        (normal_ v mv ⟨left,right.le⟩ _ ⟨left.trans west.le,east₂.le⟩))
  have l₀ := width.trans_eq eq.symm
  have r₀ := eq.trans_le hi
  obtain ⟨v,mv,left,right⟩ := (nearby before).1 ⟨lo.trans_lt l₀,r₀⟩
  obtain ⟨u,⟨west,east⟩,out⟩ := near_west off (max_lt l₀ left)
  obtain ⟨west₁,west₂⟩ := max_lt_iff.mp west
  exact (rev u ⟨west₁,east.trans_eq eq⟩).not_ge
    (stays edit old.roofSite fresh.roofSite ⟨lo.trans west₁.le,east.le.trans r₀⟩ out
      (normal_ v mv ⟨left.le,right⟩ _ ⟨west₂.le,east.le.trans right⟩))

end CrossingRange
end DCH.Unified.Merger.PhysMergerFinal.Finish
