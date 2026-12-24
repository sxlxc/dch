module
public import DCH.Unified.Merger.PhysMergerFinal.CrossingFind
import Mathlib.Tactic

/-! The incident crossing is selected from the physical queue even if
earlier, unaffected crossings and reverse rows occur before it. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical

variable {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory}
  {w : Work r I J K G u b flip p xs h f s out} {t : CursorMem} {z : SiteData}

theorem Work.matched (w : Work r I J K G u b flip p xs h f s out)
    (mem : z ∈ w.sites) (hit : FindCrossing.Matches b z) : z ∈ stream false w.hist := by
  rcases List.mem_append.mp ((collect w.hist).subset mem) with yes|no
  · exact yes
  obtain ⟨_,e,_,_,_,_,_,order,_⟩ := w.ordered.exists
  rw [order.reverse] at no
  obtain ⟨q,mq,rfl⟩ := List.mem_map.mp no
  have side : q.polarity = b := (e.toSlab.archive mq).2.2
  have diff := FindCrossing.polarity hit
  exact ((Bool.not_eq_self b).mp (diff.symm.trans side)).elim

theorem Enclosed.copied_edges (a : Enclosed w t) :
    FindCrossing.Edges (copied t w.a.pivot).heap b w.sites := by
  intro z mem hit
  obtain ⟨_,_,line,rows,_⟩ := a.fixed_crossing (w.matched mem hit) false hit.1
  exact ⟨line,rows.ref,copied_contains t _ _ _ rows.edge⟩

open FindCrossing

theorem Enclosed.seekIncident_runs (a : Enclosed w t)
    (hit : ∃ z ∈ stream false w.hist, z.lo.kind = .equality ∧ Incident z w.a.pivot.cache) :
    ∃ y z, (seekIncident b).Runs (crossingBank w t) y 648 (crossingBank w t).size ∧
      y.heap = (copied t w.a.pivot).heap ∧ z ∈ stream false w.hist ∧ z.lo.kind = .equality ∧
      Incident z w.a.pivot.cache ∧ bankRegs y 0 = .ptr z.addr ∧
      bankRegs y 1 = .ptr w.a.pivot.cache ∧ bankRegs y 2 = .ptr (copyAddr t) ∧
      Padded y (frontSource w.post).patch.rows w.q w.o ∧
      ∀ i : Fin 32, 8 ≤ i.val → bankRegs y i = bankRegs (crossingBank w t) i := by
  obtain ⟨site,mem,kind,incident⟩ := hit
  have chosen : ∃ z ∈ w.sites, Wanted b w.a.pivot.cache z :=
    ⟨site,(collect w.hist).symm.subset (List.mem_append_left _ mem),
      of_flags kind (a.stationary mem).flags,incident⟩
  let start := crossingBank w t
  have work := Fusion.Worklist_mono a.writes.queue (copied_contains t w.a.pivot)
  have head : bankRegs start 0 = front w.addresses := by
    simp (disch := first | apply Fusion.slots_ne;decide)
      only [start,crossingBank,bankRegs,Fusion.reg_saved,Store.put,high,Function.update_self,
        Function.update_of_ne]
  obtain ⟨key,copy,_⟩ := w.crossing_args t
  obtain ⟨v,z,go,hp,k,c,ptr,mz,test,stored⟩ := search_runs
    (s:=RegisterMap.gather FindCrossing.slots start) work head key a.copied_edges chosen w.small
  have run := RegisterMap.runs _ FindCrossing.slots start.reg go
  rw [RegisterMap.store_gather] at run
  let y := RegisterMap.store FindCrossing.slots start.reg v
  have highKeep (i : Fin 32) (hi : 8 ≤ i.val) : bankRegs y i = bankRegs start i := by
    apply RegisterMap.outside
    intro j
    apply Fusion.slots_ne
    change j.val ≠ i.val
    omega
  have lowKeep (i : Fin 32) : (low y).reg i = (low start).reg i :=
    RegisterMap.outside FindCrossing.slots start.reg v.reg (i:=port i)
      (fun _ => (Fusion.separate _ _).symm)
  have atSlot (i : Fin 8) : y.reg (FindCrossing.slots i) = v.reg i := RegisterMap.inside ..
  refine ⟨y,z,run,hp,w.matched mz test,test.1,stored,(atSlot 0).trans ptr,(atSlot 1).trans
    (k.trans key),(atSlot 2).trans (c.trans copy),?_,highKeep⟩
  unfold Padded
  rw [lowKeep,lowKeep,lowKeep,highKeep 16 (by decide),highKeep 17 (by decide),
    highKeep 18 (by decide),highKeep 19 (by decide)]
  exact w.crossing_tree t

/-- The selected crossing is lost at every sufficiently small perturbation,
independently of the particular equality witness. -/
theorem Work.singleton_incident_lost
    (w : Work r (single p) ⟨[],[]⟩ ∅ ∅ u true false p [] h f s out)
    (mem : z ∈ stream false w.hist) (hit : Incident z w.a.pivot.cache) :
    ∀ᶠ τ in levels,
      let S := (painted τ ⟨[],[]⟩ ∅).left.toFinset
      let V := (painted τ (single p) ∅).right.toFinset
      let T := (painted τ ⟨[],[]⟩ ∅).right.toFinset
      ∀ e : EdgeEquality S V (w.x.family τ true), z.lo.matches τ false (.equality e) →
        e.point ∉ upperClosure T := by
  filter_upwards [w.lost_iff_incident (single_delete p)] with τ test
  exact fun e low => (test z mem e low).mpr hit

end DCH.Unified.Merger.PhysMergerFinal.Start
