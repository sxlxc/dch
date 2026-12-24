module

public import DCH.Merger.PhaseBudget
public import DCH.Merger.Report
import Mathlib.Tactic

/-! Charge ordinary repair events against the stable per-input potential
of Definition 22. The selected or inverted pivots are distinct. All other
inner scan charges are confined to vertices which have left the original,
uncut facing region. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay
open scoped Classical

variable {S T U V : Finset Point} {H : Finset Shortcut}
local notation "End" => SiteEnd S T H
local notation "Event" => PhaseEvent S T H
local notation "A" => UpperChain S
local notation "D" => UpperChain U

namespace PhaseEvent

def reserved (events : List Event) : Finset Point := (vertexFinset S).filter fun z =>
  (∃ e ∈ events, e.pivot.p = z) ∨ outsideRecord events z

def selections (events : List Event) : Finset Point := (events.filterMap fun e => match e with
  | selected _ _ _ c => some c.origin | inverted .. => none).toFinset

theorem pivot_mem {events : List Event} {e : Event} (mem : e ∈ events) : e.pivot.p ∈ reserved events :=
  Finset.mem_filter.mpr ⟨mem_vertexFinset.mpr e.pivot.ray.vertex,.inl ⟨e,mem,rfl⟩⟩

theorem cardinal {events : List Event} (strict : events.Pairwise fun e f => e.pivot.p.1 < f.pivot.p.1) :
    events.length ≤ (reserved events).card := by
  let pts := events.map (fun e => e.pivot.p)
  have nd : pts.Nodup := List.pairwise_map.mpr (strict.imp (fun h eq => (h.ne (congrArg Prod.fst eq)).elim))
  have incl : pts.toFinset ⊆ reserved events := by
    intro z hz
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz); exact pivot_mem he
  simpa [pts,List.toFinset_card_of_nodup nd] using Finset.card_le_card incl

theorem outside_count (events : List Event) : (UpperChain S).countP (fun z => decide (outsideRecord events z)) ≤ (reserved events).card := by
  let L := (UpperChain S).filter (fun z => decide (outsideRecord events z))
  have nd : L.Nodup := (upperChain_increasing S).imp (fun h eq => h.ne (congrArg Prod.fst eq)) |>.filter _
  have sub : L.toFinset ⊆ reserved events := by
    intro p hp
    obtain ⟨chain,out⟩ := List.mem_filter.mp (List.mem_toFinset.mp hp)
    exact Finset.mem_filter.mpr ⟨mem_vertexFinset.mpr (mem_upperChain.mp chain),.inr (of_decide_eq_true out)⟩
  rw [List.countP_eq_length_filter]
  exact (List.toFinset_card_of_nodup nd).symm.le.trans (Finset.card_le_card sub)

end PhaseEvent

theorem phase_not_increased (old new : Finset Point) (csp : ℕ) (shrunk : upperClosure T ⊆ upperClosure V)
    (survive : ∀ v ∈ S, v ∈ old → v ∈ interior (upperClosure T) → v ∈ new) (p : Point) (hp : p ∈ S) :
    (phase S T new p).credit csp ≤ (phase S V old p).credit csp := by
  by_cases inside : p ∈ interior (upperClosure T)
  · have was := interior_mono shrunk inside
    by_cases prior : p ∈ old
    · simp [phase,hp,inside,was,prior,survive p hp prior inside]
    · simp only [phase,hp,inside,was,prior,not_true_eq_false,↓reduceIte]
      split <;> simp [Phase.credit]
  · by_cases was : p ∈ interior (upperClosure V)
    · simp only [phase,hp,inside,was,not_true_eq_false,↓reduceIte]
      split_ifs <;> simp [Phase.credit]
    · by_cases visible : p ∈ upperVertices (S ∪ V : Finset Point)
      · have after := upperVertex_persists (upperClosure_union_mono Subset.rfl shrunk) visible (Finset.mem_union_left T hp)
        simp only [phase,hp,not_true_eq_false,inside,was,visible,after,↓reduceIte,le_refl]
      · simp only [phase,hp,inside,was,visible,not_true_eq_false,↓reduceIte]
        split_ifs <;> simp [Phase.credit]

/-- The decrease on every distinct geometric charge, before a concrete
implementation assigns work to those charges. -/
theorem event_reserve_credit {W : EdgeWindows S U} {p q : End} {events : List Event}
    (cert : EventList W p q events) (model : RoofSite S T U H p.point.1 q.point.1)
    (cuts : ∀ h ∈ H, h.Local (upperClosure S) (upperClosure T)) (old : Finset Point) (csp : ℕ)
    (shrunk : upperClosure T ⊆ upperClosure V)
    (past : ∀ z ∈ upperVertices S, z.1 ∈ Ioo p.point.1 q.point.1 → z ∈ interior (upperClosure V) ∧ z ∉ old)
    (new : Finset Point) (keep : PhaseEvent.selections events ⊆ new)
    (survive : ∀ v ∈ S, v ∈ old → v ∈ interior (upperClosure T) → v ∈ new) :
    (∑ v ∈ S, (phase S T new v).credit csp)+(PhaseEvent.reserved events).card*csp ≤
      ∑ v ∈ S, (phase S V old v).credit csp := by
  let R := PhaseEvent.reserved events
  have pl : p.point.1 ≤ p.toRight.1 := by cases p with | equality => rfl | selected c => exact c.origin_mem.2
  have qr : q.toLeft.1 ≤ q.point.1 := by cases q with | equality => rfl | selected c => exact c.origin_mem.1
  have saved (v : Point) (hv : v ∈ R) : (phase S T new v).credit csp+csp ≤ (phase S V old v).credit csp := by
    obtain ⟨h,hit⟩ := Finset.mem_filter.mp hv
    have vertex := mem_vertexFinset.mp h
    have mem : v ∈ S := upperVertices_subset _ vertex
    have alternative : v.1 ∈ Ioo p.point.1 q.point.1 ∧ (v ∈ new ∨ roof D v.1 < roof A v.1) := by
      rcases hit with ⟨e,he,rfl⟩ | out
      · refine ⟨cert.interior e he,?_⟩
        obtain ⟨l,r,w,c,rfl,same,_⟩ | inv := e.old_or_new W (cert.realized e he)
        · left; apply keep; apply List.mem_toFinset.mpr; apply List.mem_filterMap.mpr
          exact ⟨_,he,congrArg some same⟩
        · exact .inr inv
      · have reversed := PhaseEvent.outside_polarity cert out
        obtain ⟨e,he,_,lo,hi⟩ := out
        have x := cert.fits e he
        exact ⟨⟨(pl.trans x.1).trans_lt lo,hi.trans_le (x.2.trans qr)⟩,.inr reversed⟩
    obtain ⟨prior,unselected⟩ := past _ vertex alternative.1
    have oldPhase : phase S V old v = .unselected := by simp only [phase,mem,prior,unselected,not_true_eq_false,↓reduceIte]
    rw [oldPhase]
    rcases alternative.2 with chosen | inverted
    · simp only [phase,mem,chosen,not_true_eq_false,↓reduceIte]; split_ifs <;> simp [Phase.credit] <;> omega
    · have out : v ∉ interior (upperClosure T) := by
        intro h
        have inRegion := (clipped_classification cuts vertex.1).2.mpr h
        rw [←model.clipped] at inRegion
        have strict := (interior_iff_roof.mp inRegion).2
        exact inverted.not_ge ((RoofSite.vertex_height vertex).symm.le.trans strict.le)
      simp only [phase,mem,not_true_eq_false,out,↓reduceIte]; split <;> simp [Phase.credit] <;> omega
  have sub : R ⊆ S := by intro v hv; exact upperVertices_subset _ (mem_vertexFinset.mp (Finset.mem_filter.mp hv).1)
  have combined := Finset.sum_le_sum (s := S) (f := fun v => (phase S T new v).credit csp + (if v ∈ R then csp else 0))
    (g := fun v => (phase S V old v).credit csp) (fun v hv => by
      by_cases z : v ∈ R
      · simpa only [z,↓reduceIte] using saved v z
      · simpa only [z,↓reduceIte,Nat.add_zero] using phase_not_increased old new csp shrunk survive v hv)
  have cost : (∑ v ∈ S, (if v ∈ R then csp else 0)) = R.card*csp := by
    rw [←Finset.sum_filter]
    have eq : S.filter (fun v => v ∈ R) = R := Finset.ext fun v => by simp; exact fun h => sub h
    simp [eq]
  rw [Finset.sum_add_distrib,cost] at combined
  exact combined

/-- When a site was previously inside with no other selected input in its
interior, all its scan charges and splitter invocations are paid for by its
outer vertex array and the drop in the original per-input potential. -/
theorem refinement_credit {read : ℝ → SiteInput S} {W : EdgeWindows S U} (windows : TightWindows W)
    {p q : End} {xs s bands calls} (run : PhaseRun read W p q xs s bands calls) (model : RoofSite S T U H p.point.1 q.point.1)
    (cuts : ∀ h ∈ H, h.Local (upperClosure S) (upperClosure T)) (old : Finset Point) (csp : ℕ) (large : 18 ≤ csp)
    (shrunk : upperClosure T ⊆ upperClosure V)
    (past : ∀ z ∈ upperVertices S, z.1 ∈ Ioo p.point.1 q.point.1 → z ∈ interior (upperClosure V) ∧ z ∉ old) :
    ∃ events : List Event, EventList W p q events ∧ ∀ new : Finset Point, PhaseEvent.selections events ⊆ new →
    (∀ v ∈ S, v ∈ old → v ∈ interior (upperClosure T) → v ∈ new) →
    (events.map (PhaseEvent.work W)).sum + calls + (∑ z ∈ S, (phase S T new z).credit csp) ≤
      2*closedColumns D p.toRight.1 q.toLeft.1 + 1 + ∑ z ∈ S, (phase S V old z).credit csp := by
  obtain ⟨events,cert,budget⟩ := refinement_budget windows run model
  refine ⟨events,cert,?_⟩
  intro new keep survive
  let R := PhaseEvent.reserved events
  have count := PhaseEvent.cardinal cert.pivots
  have areas := PhaseEvent.outside_count events
  have combined := event_reserve_credit cert model cuts old csp shrunk past new keep survive
  change _ + R.card*csp ≤ _ at combined
  have bank := Nat.mul_le_mul_left R.card large
  change events.length ≤ R.card at count
  change _ ≤ R.card at areas
  omega

end DCH.Merger
