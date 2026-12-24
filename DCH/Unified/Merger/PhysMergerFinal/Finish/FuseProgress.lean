module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FusePlan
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

open Set Overlay GuardIndex
variable {K N : Finset Shortcut} {E F : Finset Point} {Z : Set ℝ}
  {gs : List (MarkerGap S T H)} {α β : ℝ}


open CreateShortcuts MarkerGap
variable {x dst : Data} {d : Bool} {js : List Fuse.Job} {j : Fuse.Job} {M : Finset Shortcut}


/-- The current family N may differ from the initial K on earlier
intervals. On the interior of each pending gap every cut agrees. -/
def Progress (τ : Params) (x : Data) (d : Bool) (S T : Finset Point)
    (H K N : Finset Shortcut) (js : List Fuse.Job) :=
  ∃ (E : Finset Point) (gs : List (MarkerGap S T K)),
    DurableList τ E js gs ∧
    gs.Pairwise (fun u w => u.hi.1 ≤ w.lo.1) ∧
    (∀ m ∈ gs, ∀ z ∈ E, z.1 ∉ m.slab) ∧ Exits τ x d T E ∧
    (∀ A, Historical.Preserves S T K A E →
      Border.ProtectedEnds τ S T H A (History.plain x (!d))) ∧
    Historical.Preserves S T K N E ∧
    (∀ g ∈ gs, ∀ z ∈ g.slab, Agrees T K N z) ∧
    ArchiveSpacing τ S T (gs.foldl effect N) (History.plain x (!d))

theorem Schedule.begin (start : Schedule τ x d S T H K js)
    (old : Active S T K) (apart : Apart T K) :
    Progress τ x d S T H K K js := by
  obtain ⟨E,gs,jobs,ord,clear,exits,protected_,done⟩ := start
  exact ⟨E,gs,jobs,ord,clear,exits,protected_,
    ⟨fun k mk => (old k mk).2,old,apart,fun _ _ => id⟩,fun _ _ _ _ => .refl,
    done _ (restore_gaps apart ord (fun _ _ _ _ => .refl) old apart)⟩

theorem Progress.protected (at_ : Progress τ x d S T H K N js) :
    Border.ProtectedEnds τ S T H N (History.plain x (!d)) := by
  obtain ⟨_,_,_,_,_,_,done,keep,_⟩ := at_
  exact done _ keep

theorem Progress.done (at_ : Progress τ x d S T H K N []) :
    ArchiveSpacing τ S T N (History.plain x (!d)) := by
  obtain ⟨_,_,⟨_,ms,rfl⟩,_,_,_,_,_,_,goal⟩ := at_
  cases ms
  exact goal

theorem same_effect {m : MarkerGap S T K} {n : MarkerGap S T N}
    (lo : n.lo = m.lo) (hi : n.hi = m.hi) (agree : ∀ z ∈ m.slab, Agrees T K N z) :
    effect N n = effect N m := by
  have slab : n.slab = m.slab := by rw [slab,slab,lo,hi]
  have points : n.vertices = m.vertices := by rw [vertices,vertices,slab]
  have same : n.eligible (protectedCuts n) = m.eligible (protectedCuts m) := by
    rw [eligible,eligible,points]
    apply List.filter_congr
    intro p mp
    have a := agree _ (mem_vertices.mp mp).2
    apply decide_eq_decide.mpr
    exact ⟨fun f c h mc => f c (Finset.mem_filter.mpr ⟨(a.cuts _ mc).mp (Finset.mem_filter.mp h).1,
      by rw [slab]; exact (Finset.mem_filter.mp h).2⟩) mc,
      fun f c h mc => f c (Finset.mem_filter.mpr ⟨(a.cuts _ mc).mpr (Finset.mem_filter.mp h).1,
        by rw [←slab]; exact (Finset.mem_filter.mp h).2⟩) mc⟩
  unfold effect guardedCut
  simp only [same,slab]

theorem empty_effect {m : MarkerGap S T H} (notPos : ¬m.lo.1 < m.hi.1)
    (active : Active S T H) : effect H m = H := by
  have void : m.slab = ∅ := Set.Ioo_eq_empty_of_le (le_of_not_gt notPos)
  have clear : m.eligible (protectedCuts m) = [] := by
    simp [eligible,vertices,void]
  have all : protectedCuts m = H := by
    apply Finset.filter_true_of_mem
    intro k mk
    obtain ⟨p,mp,gt⟩ := (active _ mk).1
    rw [void]
    intro bad
    obtain ⟨y,le,m⟩ := mp.1
    exact bad (show p.1 ∈ k.extent (upperClosure T) from ⟨y,gt.le.trans le,m⟩)
  have no : m.guardedCut (protectedCuts m) = none := by rw [guardedCut,clear];rfl
  change protectedCuts m ∪ _ = _
  rw [no,all,Option.toFinset_none,Finset.union_empty]

theorem Progress.step (p : Progress τ x d S T H K N (j::js)) :
    ∃ (m : MarkerGap S T N) (E : Finset Point), Details τ j m ∧ m.lo.1 ≤ m.hi.1 ∧
      Exits τ x d T E ∧ (∀ z ∈ E, z.1 ∉ m.slab) ∧
      Progress τ x d S T H K (effect N m) js := by
  obtain ⟨E,gs,⟨ms,ok,rfl⟩,ord,clear,exits,protected_,keep,agree,spaced⟩ := p
  cases ok with
  | @cons _ m _ ms head rest =>
    obtain ⟨u,lo,hi,detail⟩ := head.renew keep
    have same : u.slab = m.slab := by rw [slab,slab,lo,hi]
    refine ⟨u,E,detail,by rw [lo,hi];exact head.order,exits,?_⟩
    by_cases yes : m.lo.1 < m.hi.1
    · have emit : MarkerSchedule.emit m = [m] := ite_eq_left yes
      simp only [List.flatMap_cons,emit,List.singleton_append] at ord clear agree spaced
      have here := agree m List.mem_cons_self
      have c := clear m List.mem_cons_self
      have eq := same_effect lo hi here
      obtain ⟨front,tail⟩ := List.pairwise_cons.mp ord
      have change := effect_changes u N
      have active : Active S T N := keep.active
      have apart : Apart T N := keep.apart
      obtain ⟨new_,fresh⟩ := effect_step u apart (fun _ _ => .refl) active apart
      refine ⟨by rw [same];exact c,E,_,⟨ms,rest,rfl⟩,tail,fun _ mg => clear _ (.tail _ mg),
        exits,protected_,⟨keep.prior,new_,fresh,?_⟩,?_,?_⟩
      · intro z mz old
        exact change.front (by rw [lo,hi];exact c z mz) (keep.contacts z mz old)
      · intro g mg z pos
        apply (agree g (.tail _ mg) z pos).trans
        apply change.agree
        rw [lo,hi]
        exact fun bad => bad.2.not_ge ((front _ mg).trans pos.1.le)
      rw [eq]
      exact spaced
    have empty : u.slab = ∅ := same.trans (Set.Ioo_eq_empty_of_le (le_of_not_gt yes))
    have emit : MarkerSchedule.emit m = [] := ite_eq_right yes
    simp only [List.flatMap_cons,emit,List.nil_append] at ord clear agree spaced
    rw [empty_effect (m:=u) (by rw [lo,hi];exact yes) keep.active]
    exact ⟨by simp [empty],E,_,⟨ms,rest,rfl⟩,ord,clear,exits,protected_,keep,agree,spaced⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
