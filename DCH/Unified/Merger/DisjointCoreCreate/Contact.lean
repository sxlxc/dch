module
public import DCH.Unified.Merger.DisjointCoreCreate.Transverse
public import DCH.Merger.EventLinks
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

open Set Overlay
namespace Bridge
variable {t : Params} {S : Finset Point} {xs : List Loc} {p q : Loc}

def Consecutive (xs : List Loc) (p q : Loc) := ∃ a b, xs = a ++ p :: q :: b

theorem Consecutive.mem (e : Consecutive xs p q) : p ∈ xs ∧ q ∈ xs := by
  obtain ⟨a,b,rfl⟩ := e
  simp

theorem Consecutive.eval (e : Consecutive xs p q)
    (chain : xs.map (Loc.eval t) = UpperChain S) :
    Adjacent (upperVertices S) (p.eval t) (q.eval t) := by
  obtain ⟨a,b,rfl⟩ := e
  have cut : UpperChain S = (a.map (Loc.eval t) ++ [p.eval t]) ++ q.eval t :: b.map (Loc.eval t) := by
    simp [← chain]
  have x := Publish.previous_of_cut cut
  rw [List.getLast?_concat] at x
  exact x

theorem from_adjacent (chain : xs.map (Loc.eval t) = UpperChain S) {a b : Point}
    (adj : Adjacent (upperVertices S) a b) :
    ∃ p q, Consecutive xs p q ∧ p.eval t = a ∧ q.eval t = b := by
  obtain ⟨l,r,cut⟩ := adjacent_cut adj
  have eq := chain.trans cut
  clear chain cut
  induction l generalizing xs with
  | nil =>
    match xs with
    | [] | [_] => simp at eq
    | p::q::qs =>
      simp only [List.map_cons,List.nil_append,List.cons.injEq] at eq
      exact ⟨p,q,⟨[],qs,rfl⟩,eq.1,eq.2.1⟩
  | cons v vs ih =>
    cases xs with
    | nil => simp at eq
    | cons w ws =>
      obtain ⟨p,q,⟨u,z,rfl⟩,ea,eb⟩ := ih (List.cons.inj eq).2
      exact ⟨p,q,⟨w::u,z,rfl⟩,ea,eb⟩

theorem mixed_mem (h : (p,q) ∈ mixed xs) : p ∈ xs ∧ q ∈ xs ∧ q.side = (!p.side) := by
  induction xs with
  | nil => contradiction
  | cons v vs ih =>
    cases vs with
    | nil => contradiction
    | cons u us =>
      change (p,q) ∈ mixedFrom v (u::us) at h
      rw [mixedFrom] at h
      have tail (m : (p,q) ∈ mixed (u::us)) :=
        And.intro (List.mem_cons_of_mem v (ih m).1)
          (And.intro (List.mem_cons_of_mem v (ih m).2.1) (ih m).2.2)
      split at h
      · exact tail h
      next ne =>
        rcases List.mem_cons.mp h with e|m
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
          simp only [List.mem_cons,true_or,true_and]
          cases hp : p.side <;> cases hq : q.side <;> simp [hp,hq] at ne ⊢
        exact tail m

theorem front {a b e : Point} (adj : Adjacent (upperVertices S) a b)
    (open_ : e.1 ∈ Ioo a.1 b.1) (height : e.2 = edgeHeight a b e.1) :
    e ∈ frontier (clippedRegion (upperClosure S) ∅) := by
  have cl := (mem_upperClosure_over_edge adj (p:=e) ⟨open_.1.le,open_.2.le⟩).mpr height.le
  suffices e ∈ upperHull S by simpa [clippedRegion,upperHull] using this
  refine ⟨subset_closure cl,?_⟩
  intro h
  obtain ⟨_,lt⟩ := interior_iff_roof.mp h
  have top : (e.1,roof (UpperChain S) e.1) ∈ upperClosure S :=
    closure_iff_roof.mpr ⟨(closure_iff_roof.mp cl).1,le_rfl⟩
  exact lt.not_ge ((upperEdge_support adj _ top).trans_eq height.symm)

end Bridge

end DCH.Unified.Merger.DisjointCoreCreate
