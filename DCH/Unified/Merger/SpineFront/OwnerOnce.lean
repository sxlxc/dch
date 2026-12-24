module
public import DCH.Unified.Merger.SpineFront.OwnerFree
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

namespace Crossing
open ArchivePath

def once (j : Port) : List Port → Routine 124 10
  | [] => freeSite j
  | k::ks => ifEq j k (.skip _ _) (once j ks)

def collect : List Port → Routine 124 10
  | [] => .skip _ _
  | j::js => .seq 0 (collect js) (ifEq j 34 (.skip _ _) (once j js))

def targets (x : Data) (ws : List Word) (i : ℕ) :=
  ∃ z ∈ x.both, Word.ptr z.addr ∈ ws ∧ i ∈ z.ids

variable {x : Data} {root : ℕ} {base h g k : Heap} {s t : State} {j : Port} {js : List Port}
  {z y : SiteData}

theorem once_skip (seen : s.reg j ∈ js.map s.reg) :
    (once j js).Runs s s (oneCost + js.length) s.size := by
  induction js with
  | nil => simp at seen
  | cons i is ih =>
    rw [once]
    by_cases e : s.reg j = s.reg i
    · exact (ifEq_true e (Routine.skip_runs s)).mono (by simp;omega) (by simp)
    have n : s.reg j ∈ is.map s.reg := (List.mem_cons.mp seen).resolve_left e
    exact (ifEq_false e (ih n)).mono (by simp) (by simp)

theorem once_call (fresh : s.reg j ∉ js.map s.reg)
    (go : (freeSite j).Runs s t oneCost s.size) :
    (once j js).Runs s t (oneCost + js.length) s.size := by
  induction js with
  | nil => exact go
  | cons i is ih =>
    rw [once]
    obtain ⟨diff,off⟩ := not_or.mp (mt List.mem_cons.mpr fresh)
    exact (ifEq_false diff (ih off)).mono (by simp) (by simp)

theorem site_unique (graph : Graph x root base) (mz : z ∈ x.both) :
    z.ids.Nodup ∧ ∀ w ∈ x.both, z ≠ w → List.Disjoint z.ids w.ids := by
  obtain ⟨l,r,eq⟩ := List.append_of_mem mz
  have nd := (List.nodup_append.mp (List.nodup_cons.mp graph.unique).2).2.1
  rw [eq,List.flatMap_append,List.flatMap_cons] at nd
  obtain ⟨_,rest,left⟩ := List.nodup_append.mp nd
  obtain ⟨uniq,_,right⟩ := List.nodup_append.mp rest
  refine ⟨uniq,?_⟩
  intro w mw ne i a b
  rw [eq,List.mem_append,List.mem_cons] at mw
  rcases mw with m|rfl|m
  · exact left _ (List.mem_flatMap.mpr ⟨_,m,b⟩) _ (List.mem_append_left _ a) rfl
  · contradiction
  exact right _ a _ (List.mem_flatMap.mpr ⟨_,m,b⟩) rfl

theorem Erased.thenFree {ws : List Word} (first : Erased h g (targets x ws))
    (last : Erased g k (· ∈ z.ids)) (mz : z ∈ x.both) (graph : Graph x root base) :
    Erased h k (targets x (.ptr z.addr :: ws)) := by
  have eq (i) : targets x (.ptr z.addr :: ws) i ↔ i ∈ z.ids ∨ targets x ws i := by
    constructor
    · rintro ⟨w,mw,mem,m⟩
      rcases List.mem_cons.mp mem with e|e
      · have nd := ArchivePath.unique graph
        rw [both_eq] at nd
        exact .inl (List.inj_on_of_nodup_map nd mw mz (Word.ptr.inj e) ▸ m)
      exact .inr ⟨_,mw,e,m⟩
    rintro (m|⟨w,mw,e,m⟩)
    · exact ⟨_,mz,.head _,m⟩
    exact ⟨_,mw,.tail _ e,m⟩
  constructor
  · intro i hit
    by_cases m : i ∈ z.ids
    · obtain ⟨old,off⟩ := last.removed i m
      refine ⟨?_,off⟩
      obtain ⟨q,rd⟩ := Finmap.mem_iff.mp old
      exact Finmap.mem_of_lookup_eq_some ((first.other i
        (fun n => (first.removed i n).2 old)).symm.trans rd)
    obtain ⟨old,off⟩ := first.removed i ((eq i).mp hit |>.resolve_left m)
    exact ⟨old,Finmap.lookup_eq_none.mp ((last.other i m).trans (Finmap.lookup_eq_none.mpr off))⟩
  intro i off
  obtain ⟨a,b⟩ := not_or.mp (mt (eq i).mpr off)
  exact (last.other i a).trans (first.other i b)

end Crossing

end DCH.Unified.Merger.SpineFront
