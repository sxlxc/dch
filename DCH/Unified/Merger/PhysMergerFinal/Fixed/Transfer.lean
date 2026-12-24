module
public import DCH.Unified.Merger.PhysMergerFinal.Fixed.Advance
import Mathlib.Tactic

/-! Transfer a queue invariant over a change confined to disjoint rows. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out} {z : SiteData}
  {east : Bool} {value : Word}

namespace Fixed
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
variable {v r q : State} {y x : SiteData} {g g' : Heap} {a : Enclosed w t}
  {pre post ys zs : List SiteData} {j : ℕ}

open CutList
variable {next : Word} {τ : Params} {is : List ℕ}

def Agree (g g' : Heap) (is : List ℕ) := ∀ i ∈ is, g'.lookup i = g.lookup i

theorem Agree.head (agree : Agree g g' y.ids) (head : Head g y next) : Head g' y next := by
  obtain ⟨_,_,_,_,_,_,rd,lo,hi⟩ := head
  exact ⟨_,_,_,_,_,_,(agree _ (by simp [SiteData.ids])).trans rd,
    (agree _ (by simp [SiteData.ids])).trans lo,(agree _ (by simp [SiteData.ids])).trans hi⟩

theorem Agree.worklist (agree : Agree g g' (ys.flatMap SiteData.ids))
    (work : Worklist g ys) : Worklist g' ys := by
  induction ys with
  | nil => exact trivial
  | cons y ys ih =>
    rw [List.flatMap_cons] at agree
    have same : Agree g g' y.ids := fun i m => agree i (List.mem_append_left _ m)
    exact ⟨same.head work.1,ih (fun i m => agree i (List.mem_append_right _ m)) work.2⟩

theorem Agree.closed (agree : Agree g g' y.ids) (p : ClosedSite w.x g y) : ClosedSite w.x g' y :=
  closed_transfer p fun i m => agree i ((split_keys _).mem_iff.mpr (List.mem_append_right _ m))

theorem Agree.payload (agree : Agree g g' y.ids) (p : Launch.StampedAt a g y) :
    Launch.StampedAt a g' y := by
  obtain ⟨_,_,_,head,tree⟩ := p.header
  refine ⟨?_,⟨_,_,_,(agree _ (by simp [SiteData.ids])).trans head,tree⟩,p.closed,p.flags,
    ?_,p.plain,p.length,p.inner⟩
  · intro i r rd
    exact (agree i (List.mem_append_right _ (Finset.mem_toList.mpr
      (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd))))).trans (p.storage i r rd)
  intro l m
  refine (agree _ ?_).trans (p.lines _ m)
  rcases m with lo|hi
  · simp [SiteData.ids,show y.lo.line = some l from lo]
  simp [SiteData.ids,show y.hi.line = some l from hi]

theorem Agree.source (agree : Agree g g' y.ids) (src : Source a g y) : Source a g' y :=
  ⟨src.1,fun m => ⟨(src.2.1 m).1,agree.closed (src.2.1 m).2⟩,
    fun p => ⟨agree.payload (src.2.2 p).1,(src.2.2 p).2⟩⟩

theorem Agree.target (agree : Agree g g' x.ids) (p : Refresh.Next a g τ y x) :
    Refresh.Next a g' τ y x :=
  ⟨fun m => ⟨(p.reverse m).1,agree.closed (p.reverse m).2⟩,p.inner,p.keys,
    fun h => agree.payload (p.payload h),p.fixed,p.selected⟩

theorem tail_work (src : ∀ z ∈ y::ys, Source a g z)
    (work : Refresh.Working w g (y::ys)) (p : Preserved g g' y x) :
    (∀ z ∈ ys, Source a g' z) ∧ Refresh.Working w g' ys := by
  have nd := work.nd
  rw [List.flatMap_cons,List.nodup_append] at nd
  have eq : Agree g g' (ys.flatMap SiteData.ids) :=
    fun i m => p.away i fun head => nd.2.2 _ head _ m rfl
  have off := work.off
  have live := work.live
  rw [List.flatMap_cons] at off live
  refine ⟨?_,eq.worklist work.work.2,nd.2.1,?_,p.inc work.inc
    (fun i m => off i (List.mem_append_left _ m)),fun i m => off i (List.mem_append_right _ m)⟩
  · intro z mz
    have same : Agree g g' z.ids := fun i m => eq i (List.mem_flatMap.mpr ⟨z,mz,m⟩)
    exact same.source (src z (List.mem_cons_of_mem _ mz))
  intro i m
  rw [←Finmap.mem_keys,p.keys,Finmap.mem_keys]
  exact live i (List.mem_append_right _ m)

end Fixed
end DCH.Unified.Merger.PhysMergerFinal.Start
