module
public import DCH.Unified.Merger.TwoPhaseEngine.CellEvents
public import DCH.Merger.RestoreCells
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open DCH.Merger OracleArray Overlay Set
open scoped Classical

variable {S T U : Finset Point} {H : Finset Shortcut} {W : EdgeWindows S U}
local notation "End" => SiteEnd S T H
local notation "Cert" => PointCertificate S T H
local notation "Ev" => PhaseEvent S T H

theorem CellTrace.archives {W : EdgeWindows S U} {p q : End} {s bs es} (run : CellTrace W p q s bs es)
    (t : CandidateTable S) (frame : CandidateFrame t p.point q.point s.rows) :
    ∀ a b st, StoredBand.normal a b st∈bs → (StoredBand.normal a b st).Valid ∧ CandidateFrame t a.point b.point st.rows := by
  induction run with
  | zero => simp
  | pause f later covered ord rows =>
    intro a b st mem
    obtain ⟨rfl,rfl,rfl⟩ := StoredBand.normal.inj (List.mem_singleton.mp mem)
    exact ⟨⟨rows,ord,f.bits,covered⟩,frame⟩
  | select f a c origin l r _ _ il ir =>
    obtain ⟨lf,rf⟩ := frame.ssplit _ a.real.2
    intro u v st mem
    rcases List.mem_append.mp mem with h|h
    · exact il (by simpa only [SiteEnd.point,origin,PayloadState.fresh] using lf) u v st h
    · exact ir (by simpa only [SiteEnd.point,origin,PayloadState.fresh] using rf) u v st h
  | invert f a e g hit _ _ il ir =>
    obtain ⟨lf,rf⟩ := frame.ssplit _ a.real.2
    intro u v st mem
    rcases List.mem_append.mp mem with h|h
    · exact il (lf.trimHigh e.point hit.left.2.le) u v st h
    · rcases List.mem_cons.mp h with h|h
      · cases h
      · exact ir (rf.trimLow g.point hit.right.1.le) u v st h

theorem CellTrace.available {W : EdgeWindows S U} {p q : End} {s bs es} (run : CellTrace W p q s bs es)
    (t : CandidateTable S) (frame : CandidateFrame t p.point q.point s.rows) : DCH.Merger.Available t ((bs.map StoredBand.band).map .ordinary) := by
  intro a b mem
  obtain ⟨z,hm,eq⟩ := List.mem_map.mp mem
  cases eq
  obtain ⟨g,hg,eq⟩ := List.mem_map.mp hm
  cases g with
  | inverted => cases eq
  | normal p q st =>
    obtain ⟨rfl,rfl⟩ := Band.normal.inj eq
    obtain ⟨v,fr⟩ := run.archives t frame _ _ st hg
    exact ⟨⟨st,v,fr⟩⟩

theorem CellTrace.saved {W : EdgeWindows S U} {p q : End} {s bs es} (run : CellTrace W p q s bs es)
    (normal : ∀ e f, StoredBand.inverted e f ∉ bs) : ∃ sites : StoredSites p q, Saved bs sites := by
  induction run with
  | zero eq =>
    obtain rfl := SiteEnd.column_injective eq
    exact ⟨_,.done _⟩
  | pause f later covered ord rows =>
    have ok : (StoredBand.normal _ _ ⟨_,_,later⟩).Valid := ⟨rows,ord,f.bits,covered⟩
    exact ⟨_,.step _ ok (.done _)⟩
  | select f a c eq l r _ _ ih₁ ih₂ =>
    obtain ⟨F,hF⟩ := ih₁ (fun e g hm => normal e g (List.mem_append_left _ hm))
    obtain ⟨G,hG⟩ := ih₂ (fun e g hm => normal e g (List.mem_append_right _ hm))
    exact ⟨_,hF.append hG⟩
  | invert f a e g => exact (normal e g (List.mem_append_right _ List.mem_cons_self)).elim

/-- Reverse candidates stay normal over a strictly inverted forward
streak. This applies to the physical pivot sequence at any ranks. -/
theorem CellTrace.reverse_saved {V : Finset Point} {K : Finset Shortcut}
    {p q : End} {s F es} (run : CellTrace W p q s F es)
    (forward : RoofSite T S V K p.point.1 q.point.1)
    (back : RoofSite S T U H p.point.1 q.point.1)
    (cuts : ∀ h ∈ K, h.Local (upperClosure T) (upperClosure S))
    (revCuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T))
    (spans : ∀ x ∈ Icc p.point.1 q.point.1, InnerSpan (UpperChain T) x)
    (above : ∀ x ∈ Ioo p.point.1 q.point.1, roof (UpperChain V) x < roof (UpperChain T) x) :
    (∃ sites : StoredSites p q, Saved F sites) ∧ es.length = (PhaseEvent.selections es).card := by
  obtain ⟨tile,sound⟩ := run.certificate back
  have strict (x) (h : x ∈ Ioo p.point.1 q.point.1) :=
    reverse_polarity forward back cuts revCuts (spans _ (Ioo_subset_Icc_self h))
      (Ioo_subset_Icc_self h) (above _ h)
  have normal (e g : EdgeEquality S T H) (mem : StoredBand.inverted e g ∈ F) : False := by
    obtain ⟨ll,ord,rr⟩ := tile.in_range.2 _ (List.mem_map.mpr ⟨_,mem,rfl⟩)
    obtain ⟨x,l,r⟩ := exists_between ord
    exact ((sound _ mem).2 x ⟨l,r⟩).not_gt (strict x ⟨ll.trans_lt l,r.trans_le rr⟩)
  refine ⟨run.saved normal,?_⟩
  have log := (run.events back).1
  have eq : (PhaseEvent.selections es) = (es.map (fun e => e.pivot.p)).toFinset := by
    apply congrArg List.toFinset
    rw [← List.filterMap_eq_map]
    apply List.filterMap_congr
    intro a ha
    have real := log.realized _ ha
    cases a with
    | selected => exact congrArg some real.1
    | inverted => exact ((real.polarity _ ⟨real.left.2,real.right.1⟩).not_gt
        (strict _ (log.interior _ ha))).elim
  have nd : (es.map (fun e => e.pivot.p)).Nodup :=
    List.pairwise_map.mpr (log.pivots.imp fun h eq => h.ne (congrArg Prod.fst eq))
  rw [eq,List.toFinset_card_of_nodup nd,List.length_map]

end DCH.Unified.Merger.TwoPhaseEngine
