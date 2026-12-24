module
public import DCH.Unified.Merger.DisjointCoreCreate.BackLocate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open Bridge SymbolicCreate Archive Anchors Set
namespace Back

def Left (hi : Bool) (u z : ℝ) := if hi then u ≤ z else u < z
def Right (hi : Bool) (z u : ℝ) := if hi then z < u else z ≤ u

variable {t : Params} {I J : Inputs} {x : Data} {d hi : Bool} {p q : Loc} {a : EndSpec}
  {z : SymX} {xs ys vs ws : List Loc}

theorem sections (ord : Sorted t (xs++p::q::ys)) {z : ℝ}
    (pos : Straddle hi (X t p) z (X t q)) :
    (∀ v ∈ xs++[p], Left hi (X t v) z) ∧ (∀ v ∈ q::ys, Right hi z (X t v)) := by
  obtain ⟨_,tail,cross⟩ := List.pairwise_append.mp ord
  have after_ := (List.pairwise_cons.mp (List.pairwise_cons.mp tail).2).1
  constructor
  · intro v m
    have le : X t v ≤ X t p := by
      rcases List.mem_append.mp m with m|m
      · exact (cross v m _ List.mem_cons_self).le
      rw [List.mem_singleton.mp m]
    cases hi
    · exact le.trans_lt pos.1
    exact le.trans pos.1
  intro v m
  have le : X t q ≤ X t v := by
    rcases List.mem_cons.mp m with rfl|m
    · exact le_rfl
    exact (after_ v m).le
  cases hi
  · exact pos.2.trans le
  exact pos.2.trans_le le

theorem Spec.cut (a₀ : Spec I x d hi z a p) :
    ∃ xs ys, x.lane d = xs++ys ∧ Payload.last xs = .ptr p.addr ∧
      (if hi then xs.getLast? else ys.head?) = some a.vertex ∧
      ∀ {J t}, Projection x I J t →
        (∀ v ∈ xs, Left hi (X t v) (z.evalX t)) ∧ (∀ v ∈ ys, Right hi (z.evalX t) (X t v)) := by
  obtain ⟨q,⟨xs,ys,eq⟩,vertex,test⟩ := a₀.split
  refine ⟨xs++[p],q::ys,by simp [eq],by simp [Payload.last,optPtr],?_,?_⟩
  · cases hi <;> simp [vertex,endpoint]
  intro J t pr
  exact sections (by rw [← eq];exact sorted pr d) (test pr)

theorem splice (eq : xs++ys = vs++ws) (apart : ∀ v ∈ xs, v ∉ ws) :
    ∃ us, vs = xs++us ∧ ys = us++ws := by
  induction xs generalizing vs with
  | nil => exact ⟨vs,rfl,eq⟩
  | cons v xs ih =>
    cases vs with
    | nil => exact (apart v List.mem_cons_self (by rw [← List.nil_append ws,← eq];simp)).elim
    | cons u vs =>
      obtain ⟨rfl,e⟩ := List.cons.inj eq
      obtain ⟨us,rfl,rfl⟩ := ih e fun _ m => apart _ (.tail _ m)
      exact ⟨us,rfl,rfl⟩

end Back
end DCH.Unified.Merger.DisjointCoreCreate
