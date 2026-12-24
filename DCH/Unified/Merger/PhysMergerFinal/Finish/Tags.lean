module
public import DCH.Unified.Merger.PhysMergerFinal.HistoricalReady
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Space
import all DCH.Unified.Merger.CertRefine.PerturbBridge
import Mathlib.Tactic

/-! A comparison may involve a cut tip no longer present in either
lane. Include these finitely many tags in the perturbation pool. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical

open CertRefine.PerturbBridge

variable {x : Data} {I : Inputs} {K : Finset Point} {u : Name}

private theorem sentinel (a : Logical x I K u) {p : TaggedPoint}
    (wf : wellFormedTag p) (infinite : p.tag.isFinite ≠ true) : p ∈ x.all.map Loc.point := by
  rw [Data.all,List.map_append,a.sources,a.sources]
  obtain ⟨point,tag⟩ := p
  cases tag with
  | left | right | demoted => exact (infinite rfl).elim
  | boundary b =>
    have eq : point = (0,0) := wf b rfl
    subst point
    rcases b with ⟨l,e⟩
    cases l <;> cases e <;> simp [source,wrap,guardPt]

private theorem finite_eq {U : Finset Point} {t : Params} (p q : TaggedPoint)
    (fp : p.tag.isFinite = true) (fq : q.tag.isFinite = true)
    (mp : p.pt ∈ U) (mq : q.pt ∈ U)
    (C : Tie.Coding ((Tie.guards t.1).full U)) (hc : C.send = Tie.image t.2)
    (eq : p.eval t = q.eval t) : p = q := by
  let f := Tie.guards t.1
  have ext (v : Point) (mem : v ∈ U) : v ∈ f.full U :=
    f.hidden.ext _ (f.outer.ext _ (f.gate.ext _ (f.inner.ext _ mem)))
  have inj (i j : Tie.Level) (h : Tie.image t.2 ⟨p.pt,i⟩ = Tie.image t.2 ⟨q.pt,j⟩) :
      p.pt = q.pt ∧ i = j :=
    Tie.Mark.mk.inj (C.injective (Tie.mem_pool.mpr (ext _ mp)) (Tie.mem_pool.mpr (ext _ mq))
      (by rwa [hc]))
  obtain ⟨v,i⟩ := p
  obtain ⟨w,j⟩ := q
  cases i <;> cases j <;> simp only [Tag.isFinite, Bool.false_eq_true] at fp fq
  all_goals
    simp only [TaggedPoint.eval] at eq
    obtain ⟨same,level⟩ := inj _ _ eq
    first | contradiction | (change v = w at same; rw [same])

theorem injective_at (a : Logical x I K u) (p q : TaggedPoint) :
    ∀ᶠ t in levels, wellFormedTag p → wellFormedTag q → p.eval t = q.eval t → p = q := by
  let U : Finset Point := {p.pt,q.pt}
  have mp : p.pt ∈ U := by simp [U]
  have mq : q.pt ∈ U := by simp [U]
  filter_upwards [a.geometry,supported U] with t geom sup
  obtain ⟨hs,C,hc⟩ := sup
  intro wp wq eq
  have f := (raw hs C hc p (mem_activePool_of_wellFormed wp mp)).1
  rw [eq] at f
  have agree := f.symm.trans (raw hs C hc q (mem_activePool_of_wellFormed wq mq)).1
  by_cases fin : p.tag.isFinite = true
  · exact finite_eq _ _ fin (agree.mp fin) mp mq C hc eq
  have nd : ((x.all.map Loc.point).map (TaggedPoint.eval t)).Nodup := by
    rw [List.map_map]
    exact eval_simple geom.1 geom.2.1
  exact List.inj_on_of_nodup_map nd (sentinel a wp fin) (sentinel a wq (mt agree.mpr fin)) eq

theorem finite_scope (a : Logical x I K u) (ps qs : List TaggedPoint) :
    ∀ᶠ t in levels, ∀ p ∈ ps, ∀ q ∈ qs, wellFormedTag p → wellFormedTag q →
      p.eval t = q.eval t → p = q := by
  simp only [←List.mem_toFinset (l:=ps),←List.mem_toFinset (l:=qs)]
  exact (eventually_all_finset _).mpr fun p _ => (eventually_all_finset _).mpr fun q _ =>
    injective_at a p q

end DCH.Unified.Merger.PhysMergerFinal.Finish
