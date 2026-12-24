module

public import DCH.Merger.DispatchWork
import Mathlib.Tactic

/-! Apply the stable per-input potential to an old sequence in which
every previous selected vertex in the open slab has its site boundary.
The sequence may have arbitrarily many suspended and open sites. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay OracleArray
open scoped Classical
variable {S T U V : Finset Point} {H K : Finset Shortcut}
local notation "Old" => SiteEnd S V K
local notation "Ev" => PhaseEvent S T H

theorem DispatchLog.charge_vertex {W : EdgeWindows S U} {l r : ℝ} {es : List Ev} (log : DispatchLog W l r es)
    (model : RoofSite S T U H l r) (cuts : ∀ h∈H, h.Local (upperClosure S) (upperClosure T))
    (old new : Finset Point) (csp : ℕ)
    (past : ∀ v∈upperVertices S, v.1∈Ioo l r → v∈interior (upperClosure V)) (keep : PhaseEvent.selections es ⊆ new)
    (v : Point) (hv : v∈dispatchReserve S U l r es \ old) : (phase S T new v).credit csp+csp≤(phase S V old v).credit csp := by
  obtain ⟨h,no⟩ := Finset.mem_sdiff.mp hv
  obtain ⟨vert,col,why⟩ := Finset.mem_filter.mp h
  have vertex := mem_vertexFinset.mp vert
  have mem : v∈S := upperVertices_subset _ vertex
  have prior := past v vertex col
  have oldPhase : phase S V old v=.unselected := by simp [phase,mem,prior,no]
  rw [oldPhase]
  have selected_or_above : v∈new ∨ roof (UpperChain U) v.1<roof (UpperChain S) v.1 := by
    rcases why with ⟨e,he,rfl⟩|out
    · obtain ⟨l',r',w,c,rfl,same,_⟩|inv := e.old_or_new W (log.realized e he)
      · exact .inl (keep (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,he,congrArg some same⟩)))
      · exact .inr inv
    · exact .inr out
  rcases selected_or_above with chosen|above
  · simp only [phase,mem,chosen,not_true_eq_false,↓reduceIte]; split_ifs <;> simp [Phase.credit] <;> omega
  · have outside : v ∉ interior (upperClosure T) := by
      intro inside
      have yes := (clipped_classification cuts vertex.1).2.mpr inside
      rw [←model.clipped] at yes
      exact above.not_ge ((RoofSite.vertex_height vertex).symm.le.trans (interior_iff_roof.mp yes).2.le)
    simp only [phase,mem,outside,not_true_eq_false,↓reduceIte]; split <;> simp [Phase.credit] <;> omega

theorem DispatchLog.phase_reserve {W : EdgeWindows S U} {l r : ℝ} {es : List Ev} (log : DispatchLog W l r es)
    (model : RoofSite S T U H l r) (cuts : ∀ h∈H, h.Local (upperClosure S) (upperClosure T))
    (old new : Finset Point) (csp : ℕ) (shrunk : upperClosure T⊆upperClosure V)
    (past : ∀ v∈upperVertices S, v.1∈Ioo l r → v∈interior (upperClosure V)) (keep : PhaseEvent.selections es ⊆ new)
    (survive : ∀ v∈S, v∈old → v∈interior (upperClosure T) → v∈new) :
    (∑ v ∈ S, (phase S T new v).credit csp) + ((dispatchReserve S U l r es) \ old).card*csp ≤
      ∑ v ∈ S, (phase S V old v).credit csp := by
  let R := (dispatchReserve S U l r es) \ old
  have sub : R⊆S := by
    intro v hv
    exact upperVertices_subset _ (mem_vertexFinset.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).1)
  have charges (v : Point) (hv : v∈R) := log.charge_vertex model cuts old new csp past keep v hv
  have total := Finset.sum_le_sum (s:=S) (f:=fun v => (phase S T new v).credit csp + (if v∈R then csp else 0))
    (g:=fun v => (phase S V old v).credit csp) (fun v hv => by
      by_cases h : v∈R
      · simpa only [h,↓reduceIte] using charges v h
      · simpa only [h,↓reduceIte,Nat.add_zero] using phase_not_increased old new csp shrunk survive v hv)
  have amount : (∑ v ∈ S, (if v∈R then csp else 0))=R.card*csp := by
    rw [←Finset.sum_filter]
    have eq : S.filter (fun v => v∈R)=R := Finset.ext fun z => by simp; exact fun hz => sub hz
    simp [eq]
  rw [Finset.sum_add_distrib,amount] at total
  exact total

theorem DispatchLog.old_count {W : EdgeWindows S U} {l r : ℝ} {es : List Ev} (_log : DispatchLog W l r es)
    (old : Finset Point) (guards : List ℝ) (covers : ∀ v∈upperVertices S, v.1∈Ioo l r → v∈old → v.1∈guards) :
    (dispatchReserve S U l r es∩old).card≤guards.length := by
  let Q := dispatchReserve S U l r es∩old
  have info {v : Point} (hv : v∈Q) : v∈upperVertices S ∧ v.1∈Ioo l r ∧ v∈old := by
    obtain ⟨vR,prior⟩ := Finset.mem_inter.mp hv
    obtain ⟨vert,loc,_⟩ := Finset.mem_filter.mp vR
    exact ⟨mem_vertexFinset.mp vert,loc,prior⟩
  have same : (Q.image Prod.fst).card=Q.card := Finset.card_image_of_injOn (fun a ha b hb eq => upperVertex_x_injective (info ha).1 (info hb).1 eq)
  have sub : Q.image Prod.fst ⊆ guards.toFinset := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    exact List.mem_toFinset.mpr (covers v (info hv).1 (info hv).2.1 (info hv).2.2)
  exact same.symm.le.trans ((Finset.card_le_card sub).trans (List.toFinset_card_le guards))

theorem dispatch_phase_payment {p q : Old} {ss : StoredSites p q} {a : Updated T U H p} {arr F}
    (pass : StoredDispatch (sharpWindows S U) ss a arr F) (model : RoofSite S T U H p.point.1 q.point.1)
    (cuts : ∀ h∈H, h.Local (upperClosure S) (upperClosure T)) (old : Finset Point) (csp : ℕ) (large : 41≤csp)
    (shrunk : upperClosure T⊆upperClosure V) (past : ∀ v∈upperVertices S, v.1∈Ioo p.point.1 q.point.1 → v∈interior (upperClosure V))
    (covers : ∀ v∈upperVertices S, v.1∈Ioo p.point.1 q.point.1 → v∈old → v.1∈ss.cuts) :
    ∃ (z : Expenses) (es : List Ev), DispatchExpenses (sharpWindows S U) pass z ∧ DispatchLog (sharpWindows S U) p.point.1 q.point.1 es ∧ (es.map (PhaseEvent.work (sharpWindows S U))).sum=z.rayWork ∧
      ∀ new : Finset Point, PhaseEvent.selections es ⊆ new → (∀ v∈S, v∈old → v∈interior (upperClosure T) → v∈new) →
      z.rounds+z.saved+z.visits+z.rayWork+(∑ v∈S, (phase S T new v).credit csp) ≤
      ss.energy+6*openColumns (UpperChain U) p.point.1 q.point.1+103*ss.cuts.length+∑ v∈S, (phase S V old v).credit csp := by
  obtain ⟨z,ex,expenses⟩ := dispatch_payment pass model
  obtain ⟨es,log,_,events,work⟩ := ex.log
  refine ⟨z,es,ex,log,work,?_⟩
  intro new keep survive
  let R := dispatchReserve S U p.point.1 q.point.1 es
  have geom := log.work sharpWindows_tight
  have ep := log.pivot_count
  have inv := inversion_count_le (S:=S) (U:=U) (l:=p.point.1) (r:=q.point.1) es
  have cut := log.old_count old ss.cuts covers
  have amount := log.phase_reserve model cuts old new csp shrunk past keep survive
  have count := Finset.card_sdiff_add_card_inter R old
  have funding := Nat.mul_le_mul_left (R \ old).card large
  change (∑ v∈S, (phase S T new v).credit csp)+(R \ old).card*csp≤_ at amount
  change _≤R.card at ep inv
  change (R∩old).card≤_ at cut
  unfold endpointColumns at expenses
  omega


section
open TreeSplitter
variable {G : Finset Shortcut}
local notation "U" => discretize T H
local notation "D" => discretize S K
local notation "Prior" => SiteEnd S V G

/-- Both polarity phases with exact original-boundary contacts and reusable
cells. Include the first-phase geometry and splitter account in the
same inequality as all intersite forward and reverse rank partitions. -/
theorem restored_repair_paid {p q : Prior} (sites : StoredSites p q)
    (inner : CandidateTable S) (prior : sites.Framed inner)
    (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (cuts : ∀ h ∈ H, h.Local (upperClosure S) (upperClosure T)) (reverseCuts : ∀ k ∈ K, k.Local (upperClosure T) (upperClosure S))
    (shrinking : clippedRegion (upperClosure T) H ⊆ clippedRegion (upperClosure V) G)
    (domains : ∀ x ∈ Icc p.point.1 q.point.1, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    (guards : roof (UpperChain S) p.point.1 ≤ cap T H p.point.1 ∧ roof (UpperChain S) q.point.1 ≤ cap T H q.point.1)
    (width : p.point.1 < q.point.1)
    (arr : ColumnArray (UpperChain U)) (reverseArr : ColumnArray (UpperChain T)) (records : CandidateTable T)
    (valid : ∀ x ∈ Icc p.point.1 q.point.1, arr.Valid x) (vRev : ∀ x ∈ Icc p.point.1 q.point.1, reverseArr.Valid x)
    (old : Finset Point) (csp : ℕ) (large : 41≤csp) (shrunk : upperClosure T⊆upperClosure V)
    (past : ∀ v∈upperVertices S, v.1∈Ioo p.point.1 q.point.1 → v∈interior (upperClosure V))
    (covers : ∀ v∈upperVertices S, v.1∈Ioo p.point.1 q.point.1 → v∈old → v.1∈sites.cuts) :
    ∃ (a : Updated T U H p) (found : List (SiteBand S T H)) (certs : List (List (CertifiedPiece S T H K)))
      (last : ColumnArray (UpperChain T)) (lookup : ℕ),
      ∃ pass : StoredDispatch (sharpWindows S U) sites a arr found,
      (∀ z : Point, z.1 ∈ Icc p.point.1 q.point.1 →
        ((∃ e ∈ found.flatMap SiteBand.handles, e.point=z) ↔ z ∈ upperHull S ∧ z ∈ upperHull T)) ∧
      StoredSecond (sharpWindows T D) records reverseArr (SiteBand.fuse found) last certs lookup ∧
      lookup+SplitArray.potential last.keys.size ≤ SplitArray.potential reverseArr.keys.size+23*(SiteBand.fuse found).length ∧
      (∀ z∈certs.flatten, Nonempty (z.Archived inner records)) ∧
      CertifiedPiece.Tiles p.point.1 q.point.1 certs.flatten ∧
      ∃ (charges : Expenses) (es : List (PhaseEvent S T H)), DispatchExpenses (sharpWindows S U) pass charges ∧
        DispatchLog (sharpWindows S U) p.point.1 q.point.1 es ∧ (es.map (PhaseEvent.work (sharpWindows S U))).sum=charges.rayWork ∧
        ∀ new : Finset Point, PhaseEvent.selections es ⊆ new → (∀ v∈S, v∈old → v∈interior (upperClosure T) → v∈new) →
        let z := arr.splitSites sites.cuts
        z.work+(z.cuts.map (fun e => SplitArray.potential e.1.keys.size)).sum+SplitArray.potential z.last.keys.size+
          lookup+SplitArray.potential last.keys.size+charges.rounds+charges.saved+charges.visits+charges.rayWork+(∑ v∈S, (phase S T new v).credit csp) ≤
          SplitArray.potential arr.keys.size+SplitArray.potential reverseArr.keys.size+sites.energy+
          6*openColumns (UpperChain U) p.point.1 q.point.1+114*sites.cuts.length+23*(SiteBand.fuse found).length+
          ∑ v∈S, (phase S V old v).credit csp := by
  obtain ⟨a,found,certs,last,lookup,pass,eqs,second,cost,archive,tile,init⟩ := restored_repair sites inner prior gp dis cuts
    reverseCuts shrinking domains guards width arr reverseArr records valid vRev
  have sp {L : List Point} {x : ℝ} (h : InnerSpan L x) : Spans L x :=
    ⟨let ⟨p,hp,le⟩ := h.1; ⟨p,hp,le.le⟩,let ⟨p,hp,le⟩ := h.2; ⟨p,hp,le.le⟩⟩
  have ord (v : Point) (mem : v∈upperVertices S) : v∉upperHull T :=
    no_partner_boundary gp (upperVertices_subset _ mem) (Finset.disjoint_left.mp dis (upperVertices_subset _ mem))
  have model := RoofSite.of_shortcuts cuts (fun x h => (domains x h).2) (fun x h => sp (domains x h).1) (fun v h _ => ord v h)
  obtain ⟨z,es,paid,log,rays,bound⟩ := dispatch_phase_payment pass model cuts old csp large shrunk past covers
  refine ⟨a,found,certs,last,lookup,pass,eqs,second,cost,archive,tile,z,es,paid,log,rays,?_⟩
  intro new keep survive
  have := bound new keep survive
  dsimp only at init ⊢
  omega

end

end DCH.Merger
