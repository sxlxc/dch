module

public import DCH.Merger.SearchSpineHome
import Mathlib.Tactic

/-! Collect the station names incident to an emitted sublist.
This walk is linear in the new records, even when the sublist has a
large exterior on both sides. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

open Links
variable {g : Store} {d e m : Point} {ps qs : List Point}


def stops (a : Point) (xs : Tape) := a::xs.map (fun x => x.2.1)

def pointers (b : Point) (ps : List Point) := ps.map (fun q => (q,atGuard b q))

def visits (g : Store) : Tape → TimeM ℕ (List (Point × Ref))
  | [] => do TimeM.tick 1; pure []
  | x::xs => do
    TimeM.tick 8
    let more ← visits g xs
    pure ((x.2.1,g.next (ref x))::more)

/-- The first emitted record holds its own pointer. For each record
read its right endpoint and next pointer and write one scratch cell. -/
def addresses (g : Store) : Tape → TimeM ℕ (List (Point × Ref))
  | [] => do TimeM.tick 1; pure []
  | x::xs => do
    TimeM.tick 6
    let out ← visits g (x::xs)
    pure ((x.1,ref x)::out)

theorem ordered_stops (line : Line a b xs) :
    (stops a xs).Pairwise (fun x y => x.1<y.1) := by
  induction line with
  | nil => exact List.pairwise_singleton ..
  | cons x w tail ih =>
    refine List.pairwise_cons.mpr ⟨?_,ih⟩
    intro p h
    rcases List.mem_cons.mp h with rfl|later
    · exact w
    obtain ⟨y,m,rfl⟩ := List.mem_map.mp later
    obtain ⟨low,lt,_⟩ := tail.bounds m
    exact w.trans (low.trans_lt lt)

theorem Line.stop_bounds (line : Line a b xs) (mem : d∈stops a xs) : d.1∈Icc a.1 b.1 := by
  rcases List.mem_cons.mp mem with rfl|later
  · refine ⟨le_rfl,?_⟩
    induction line with
    | nil => exact le_rfl
    | cons _ lt _ ih => exact lt.le.trans (ih List.mem_cons_self)
  obtain ⟨y,m,rfl⟩ := List.mem_map.mp later
  obtain ⟨low,lt,high⟩ := line.bounds m
  exact ⟨low.trans lt.le,high⟩

theorem Line.first_stop (line : Line a b xs) (hit : d∈stops a xs)
    (before : d.1≤a.1) : d=a := by
  rcases List.mem_cons.mp hit with rfl|later
  · rfl
  exact ((List.pairwise_cons.mp (ordered_stops line)).1 d later).not_ge before |>.elim

theorem Line.last_stop (line : Line a b xs) : b∈stops a xs := by
  induction line with
  | nil => exact List.mem_cons_self
  | cons x _ _ ih => exact .tail _ ih

theorem Line.final_stop (line : Line a b xs) (hit : d∈stops a xs)
    (after : b.1≤d.1) : d=b := by
  induction line with
  | nil => exact List.mem_singleton.mp hit
  | cons x w tail ih =>
    rcases List.mem_cons.mp hit with eq|later
    · subst d
      exact (w.not_ge ((tail.stop_bounds List.mem_cons_self).2.trans after)).elim
    · exact ih later after

theorem visits_exact (line : Line a b ys) (valid : Valid g ys) (sub : xs⊆ys) :
    (visits g xs).ret=pointers b (xs.map (fun x => x.2.1)) ∧
    (visits g xs).time=8*xs.length+1 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨eq,cost⟩ := ih (fun _ m => sub (.tail _ m))
    have m := sub List.mem_cons_self
    have hop := (next_guard valid.chain line m).1
    rw [line.ref_eq m] at hop
    simp only [visits,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick,TimeM.ret_pure,
      TimeM.time_pure,eq,cost,hop,List.length_cons,pointers,List.map_cons]
    exact ⟨trivial,by omega⟩

theorem addresses_exact (line : Line a c ys) (valid : Valid g ys) (sub : xs⊆ys)
    (cut : Line d e xs) (wide : d.1<e.1) :
    (addresses g xs).ret=pointers c (stops d xs) ∧
    (addresses g xs).time=8*xs.length+7 := by
  cases cut with
  | nil => exact wide.false.elim
  | cons x w tail =>
    obtain ⟨eq,cost⟩ := visits_exact line valid sub
    simp only [addresses,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick,TimeM.ret_pure,
      TimeM.time_pure,eq,cost,stops,pointers,List.map_cons,line.ref_eq (sub List.mem_cons_self)]
    exact ⟨trivial,by omega⟩

end Spine
end DCH.Merger.ReversePatch
