module
public import DCH.Unified.Merger.DisjointCoreCreate.Mixed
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

open TieBookWrapper (bit Split Name)
open DCH.JoinDelete.Physical (Directory)

namespace Bridge

def Path (h : Heap) : List Loc → Prop
  | [] => True
  | v::vs => (∃ r, h.lookup v.addr = some r ∧ r 9 = first vs ∧
      r 4 = bit v.side ∧ r 5 = .ptr v.node) ∧ Path h vs

variable {x : Data} {h f k : Heap} {xs ys : List Loc} {v : Loc}

theorem path_from (body : Assembled x h) (part : Split k h f)
    (eq : x.hull = xs ++ ys) : Path k ys := by
  induction ys generalizing xs with
  | nil => trivial
  | cons v ys ih =>
    have m : v ∈ x.hull := by rw [eq];simp
    have lane : ∃ b, v ∈ x.lane b := by
      rcases List.mem_append.mp (body.hull m) with a|a
      · exact ⟨false,a⟩
      exact ⟨true,a⟩
    refine ⟨?_,ih (xs:=xs++[v]) (by simp [eq])⟩
    obtain ⟨b,hv⟩ := lane
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hv
    obtain ⟨_,_,_,p,q,links,lk⟩ := (body.lanes b).cells i hi
    rw [Data.hullLinks,ite_eq_left (List.mem_map_of_mem m),eq] at links
    have nd := body.simple
    rw [eq] at nd
    exact ⟨_,part.read lk,links.2.trans (link_index nd).2,rfl,rfl⟩

/-- The first mixed edge is returned with the suffix starting at its right endpoint. -/
inductive Result : List Loc → Word → List Loc → Prop
  | done {xs : List Loc} (empty : mixed xs = []) : Result xs .nil []
  | hit {xs : List Loc} {p q : Loc} {qs : List Loc} (edge : mixed xs = (p,q)::mixed (q::qs))
      (shorter : (q::qs).length < xs.length) : Result xs (.ptr p.addr) (q::qs)

theorem Result.bound {w} (res : Result xs w ys) : ys.length ≤ xs.length := by
  cases res with
  | done => simp
  | hit _ lt => exact lt.le

theorem Result.skip {p q : Loc} {qs : List Loc} {w} (res : Result (q::qs) w ys)
    (same : p.side = q.side) : Result (p::q::qs) w ys := by
  have eq : mixed (p::q::qs) = mixed (q::qs) := by simp [mixed,mixedFrom,same]
  cases res with
  | done e => exact .done (eq.trans e)
  | hit e lt => exact .hit (eq.trans e) (lt.trans (by simp))

theorem one {p q : Loc} {qs : List Loc} (diff : p.side ≠ q.side) :
    Result (p::q::qs) (.ptr p.addr) (q::qs) :=
  .hit (by simp [mixed,mixedFrom,diff]) (by simp)

end Bridge

end DCH.Unified.Merger.DisjointCoreCreate
