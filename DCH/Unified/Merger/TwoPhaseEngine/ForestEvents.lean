module
public import DCH.Unified.Merger.TwoPhaseEngine.JobCertificate
public import DCH.Unified.Merger.TwoPhaseEngine.CellPreserves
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


open DisjointCore PerturbCmp
namespace Refine
variable {τ : Params} {js : List (Job S T H)} {ys : List SiteData}
  {es : List (PhaseEvent S T H)}

def Separated (js : List (Job S T H)) :=
  js.Pairwise fun a b => b.d.point.1 ≤ a.a.point.1

def Chosen (e : Ev) :=
  ∃ lo hi v c, e = PhaseEvent.selected lo hi v c ∧ c.origin = e.pivot.p

theorem Forest.ordered (trace : Forest W τ js ys es) (sep : Separated js) :
    es.Pairwise (fun e f => e.pivot.p.1 < f.pivot.p.1) ∧
    ∀ e ∈ es, Chosen e ∧ ∃ j ∈ js, e.pivot.p.1 ∈ Ioo j.a.point.1 j.d.point.1 := by
  induction trace with
  | nil => simp
  | @cons j js vs zs F log rest valid run _ _ ih =>
    obtain ⟨bound,smaller⟩ := List.pairwise_cons.mp sep
    obtain ⟨ord,cover⟩ := ih smaller
    obtain ⟨model,pos⟩ := valid.2
    have events := (run.events model).1
    constructor
    · refine List.pairwise_append.mpr ⟨ord,events.pivots,?_⟩
      intro e m f n
      obtain ⟨k,mem,_,hi⟩ := (cover _ m).2
      exact (hi.trans_le (bound k mem)).trans (events.interior f n).1
    intro e m
    rcases List.mem_append.mp m with pre|here
    · obtain ⟨h,k,mem,loc⟩ := cover e pre
      exact ⟨h,k,.tail _ mem,loc⟩
    have real := events.realized e here
    refine ⟨?_,j,List.mem_cons_self,events.interior e here⟩
    cases e with
    | selected => exact ⟨_,_,_,_,rfl,real.1⟩
    | inverted => exact ((real.polarity _ ⟨real.left.2,real.right.1⟩).not_gt
        (pos _ (events.interior _ here))).elim

theorem Forest.selected_count (trace : Forest W τ js ys es) (sep : Separated js) : es.length = (PhaseEvent.selections es).card := by
  obtain ⟨ord,cover⟩ := trace.ordered sep
  have eq : PhaseEvent.selections es = (es.map (fun e => e.pivot.p)).toFinset := by
    apply congrArg List.toFinset
    rw [← List.filterMap_eq_map]
    apply List.filterMap_congr
    intro e m
    obtain ⟨_,_,_,_,rfl,h⟩ := (cover _ m).1
    exact congrArg some h
  have nd : (es.map (fun e => e.pivot.p)).Nodup :=
    List.pairwise_map.mpr (ord.imp fun h eq => h.ne (congrArg Prod.fst eq))
  rw [eq,List.toFinset_card_of_nodup nd,List.length_map]

end Refine

end DCH.Unified.Merger.TwoPhaseEngine
