module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseSeekSelected
import Mathlib.Tactic

/-! Both physical registers are nil precisely when no eligible point remains. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Seek
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}


variable {ll rr : Option Loc}

theorem endpoints (lc : ∀ v ∈ ll, v ∈ xs) (rc : ∀ v ∈ rr, v ∈ xs)
    (cs : Comparisons τ xs)
    (sorted : xs.Pairwise (fun p q => (p.eval τ).1 < (q.eval τ).1)) :
    let vs := selection ll rr xs
    front (vs.map Loc.addr) = (if accept ll rr then token ll else .nil) ∧
    optPtr (vs.map Loc.addr).getLast? = (if accept ll rr then token rr else .nil) := by
  rcases ll with _ | l
  · simp [selection,pastLeft,accept,front,optPtr]
  rcases rr with _ | r
  · simp [selection,upto,accept,front,optPtr]
  let ys := selection (some l) (some r) xs
  change front (ys.map Loc.addr) = _ ∧ optPtr (ys.map Loc.addr).getLast? = _
  have ml := lc l rfl
  have mr := rc r rfl
  have member (v : Loc) : v ∈ ys ↔ v ∈ xs ∧ (l.eval τ).1 ≤ (v.eval τ).1 ∧
      (v.eval τ).1 ≤ (r.eval τ).1 := by
    simp only [ys,selection,List.mem_filter,decide_eq_true_eq,pastLeft,upto,Option.mem_def,
      Option.some.injEq,exists_eq_left']
    exact and_congr_right fun mv => and_congr (cs l ml v mv) (cs v mv r mr)
  have acc : accept (some l) (some r) ↔ (l.eval τ).1 ≤ (r.eval τ).1 := cs _ ml _ mr
  by_cases yes : accept (some l) (some r)
  · have pos := acc.mp yes
    have a : l ∈ ys := (member l).mpr ⟨ml,le_rfl,pos⟩
    have b : r ∈ ys := (member r).mpr ⟨mr,pos,le_rfl⟩
    have order : ys.Pairwise (fun p q => (p.eval τ).1 < (q.eval τ).1) := sorted.filter _
    have low : ys.head? = some l := by
      obtain ⟨u,w,eq⟩ := List.append_of_mem a
      cases u with
      | nil => simp [eq]
      | cons v vs =>
        have cond := ((member _).mp (show v ∈ ys by simp [eq])).2.1
        rw [eq,List.cons_append] at order
        exact (cond.not_gt ((List.pairwise_cons.mp order).1 l (by simp))).elim
    have high : ys.getLast? = some r := by
      obtain ⟨u,w,eq⟩ := List.append_of_mem b
      cases w with
      | nil => simp [eq]
      | cons v vs =>
        have cond := ((member _).mp (show v ∈ ys by simp [eq])).2.2
        rw [eq,List.pairwise_append] at order
        exact (cond.not_gt ((List.pairwise_cons.mp order.2.1).1 v List.mem_cons_self)).elim
    rw [ite_eq_left yes,ite_eq_left yes,front,List.head?_map,List.getLast?_map,low,high]
    exact ⟨rfl,rfl⟩
  have nil : ys = [] := List.eq_nil_iff_forall_not_mem.mpr (fun v mv =>
    let bounds := ((member v).mp mv).2
    yes (acc.mpr (bounds.1.trans bounds.2)))
  rw [ite_eq_right yes,ite_eq_right yes,nil]
  exact ⟨rfl,rfl⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Seek
