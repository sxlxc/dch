module

public import DCH.Merger.DispatchEvents
import Mathlib.Tactic

/-! Global geometric charges for the whole old-site sequence. Each
inner inverted column or event pivot enters the charged set once. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay OracleArray
open scoped Classical
variable {S T U V : Finset Point} {H K : Finset Shortcut}
local notation "Old" => SiteEnd S V K
local notation "Ev" => PhaseEvent S T H
local notation "A" => UpperChain S
local notation "B" => UpperChain U

theorem DispatchLog.work {W : EdgeWindows S U} {es : List Ev} {l r : ℝ} (log : DispatchLog W l r es) (w : TightWindows W) :
    (es.map (PhaseEvent.work W)).sum ≤ 2*openColumns B l r + 2*invertedColumns S U l r + 14*es.length := by
  have total (xs : List Ev) (real : ∀ e∈xs, e.Realized W) :
      (xs.map (PhaseEvent.work W)).sum≤2*(xs.map (fun e => openColumns B e.low e.high)).sum+
        2*(xs.map (fun e => e.innerCharge A)).sum+14*xs.length := by
    induction xs with
    | nil => simp
    | cons e xs ih =>
      have := ih (fun f h => real _ (.tail e h))
      have := e.work_le W w (real _ List.mem_cons_self)
      simp only [List.map_cons,List.sum_cons,List.length_cons]; omega
  have bound := total es log.realized
  have a := PhaseEvent.sum_swept es A true log.apart
  have b := PhaseEvent.sum_swept es B false log.apart
  simp only [↓reduceIte,Bool.false_eq_true] at a b
  rw [a,b] at bound
  have outer : PhaseEvent.countSwept es B false≤openColumns B l r := by
    apply List.countP_mono_left
    simp only [decide_eq_true_eq]
    rintro z _ ⟨e,he,_,lo,hi⟩
    exact ⟨(log.extent e he).1.trans_lt lo,hi.trans_le (log.extent e he).2⟩
  have inner : PhaseEvent.countSwept es A true ≤ invertedColumns S U l r := by
    apply List.countP_mono_left
    simp only [decide_eq_true_eq,true_implies]
    rintro z _ ⟨e,he,rev,lo,hi⟩
    refine ⟨⟨(log.extent e he).1.trans_lt lo,hi.trans_le (log.extent e he).2⟩,?_⟩
    cases e with
    | selected => cases rev
    | inverted => exact (log.realized _ he).polarity z.1 ⟨lo,hi⟩
  omega

def dispatchReserve (S U : Finset Point) {T : Finset Point} {H : Finset Shortcut} (l r : ℝ) (es : List (PhaseEvent S T H)) : Finset Point :=
  (vertexFinset S).filter fun z => z.1∈Ioo l r ∧ ((∃ e∈es, e.pivot.p=z) ∨ roof (UpperChain U) z.1 < roof (UpperChain S) z.1)

theorem DispatchLog.pivot_count {W : EdgeWindows S U} {l r : ℝ} {es : List Ev} (log : DispatchLog W l r es) :
    es.length≤(dispatchReserve S U l r es).card := by
  let pts := es.map fun e => e.pivot.p
  have nd : pts.Nodup := List.pairwise_map.mpr (log.pivots.imp fun h eq => h.ne (congrArg Prod.fst eq))
  have sub : pts.toFinset ⊆ dispatchReserve S U l r es := by
    intro v h
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact Finset.mem_filter.mpr ⟨mem_vertexFinset.mpr e.pivot.ray.vertex,log.inside e he,.inl ⟨e,he,rfl⟩⟩
  simpa [List.toFinset_card_of_nodup nd,pts] using Finset.card_le_card sub

theorem inversion_count_le {l r : ℝ} (es : List Ev) : invertedColumns S U l r≤(dispatchReserve S U l r es).card := by
  let xs := (UpperChain S).filter fun z => decide (z.1∈Ioo l r ∧ roof B z.1<roof A z.1)
  have nd : xs.Nodup := ((upperChain_increasing S).imp (fun h eq => h.ne (congrArg Prod.fst eq))).filter _
  have sub : xs.toFinset⊆dispatchReserve S U l r es := by
    intro z hz
    obtain ⟨vert,yes⟩ := List.mem_filter.mp (List.mem_toFinset.mp hz)
    obtain ⟨col,inv⟩ := of_decide_eq_true yes
    exact Finset.mem_filter.mpr ⟨mem_vertexFinset.mpr (mem_upperChain.mp vert),col,.inr inv⟩
  rw [invertedColumns,List.countP_eq_length_filter]
  exact (List.toFinset_card_of_nodup nd).symm.le.trans (Finset.card_le_card sub)

end DCH.Merger
