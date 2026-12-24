module
public import DCH.Unified.Merger.DisjointCore.LaneOwn
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

namespace InitLane
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Mem Micro Code Split bit)
open FingerTree24Mut (Step)
open PerturbCmp
open CertRefine.PerturbBridge (guardPt wrap)
variable {d : Directory} {b : Bool} {a f h : Heap} {vs : List Loc} {s : Mem}

variable {k : Heap} {ads ls : List ℕ}

private theorem changed (writes : List.Forall₂ (fun l j => ∃ r, h.lookup l = some r ∧
      k.lookup l = some (Function.update r 5 (.ptr j))) ls ads)
    {i : ℕ} (m : i ∈ ls) : ∃ r j, h.lookup i = some r ∧
      k.lookup i = some (Function.update r 5 (.ptr j)) := by
  induction writes with
  | nil => contradiction
  | cons p _ ih =>
    rcases List.mem_cons.mp m with rfl|m
    · obtain ⟨r,old,new⟩ := p
      exact ⟨_,_,old,new⟩
    exact ih m

theorem preserved (ed : Relink.Installed h k ls ads) : LinksPreserved h k := by
  intro i r read
  by_cases m : i ∈ ls
  · obtain ⟨u,j,old,new⟩ := changed ed.2.2 m
    obtain rfl := Option.some.inj (old.symm.trans read)
    exact ⟨_,new,rfl,rfl,rfl⟩
  exact ⟨_,(ed.2.1 _ m).trans read,rfl,rfl,rfl⟩

theorem frame (part : Split h a f) (back : Back d b a .nil vs.reverse)
    (ed : Relink.Installed h k (vs.map Loc.addr) ads) :
    ∃ z, Split k z f ∧ locators.owns (first vs) z ∧ z.keys = a.keys := by
  have links : LinksPreserved a k := fun i r rd => preserved ed i r (part.read rd)
  obtain ⟨z,own,keys,sub⟩ := back.owned (g:=∅) links [] Chain.nil rfl
    (rows_disjoint_comm (TieBookWrapper.emptySep _)) (fun i r lk =>
      False.elim (Finmap.notMem_empty (Finmap.mem_of_lookup_eq_some lk)))
  rw [List.reverse_reverse,List.append_nil] at own
  simp only [Finmap.keys_empty,Finset.union_empty] at keys
  have sep := TieBookWrapper.sepKeys keys part.sep
  refine ⟨z,⟨?_,sep⟩,own,keys⟩
  apply Finmap.ext_lookup
  intro i
  by_cases m : i ∈ z
  · obtain ⟨r,lk⟩ := Finmap.mem_iff.mp m
    exact (sub _ _ lk).trans (leftRead lk).symm
  have out : i ∉ a := by simpa only [← Finmap.mem_keys,keys] using m
  have miss : i ∉ vs.map Loc.addr := by
    intro hit
    exact out (back.names.2 i (by simpa using hit))
  rw [ed.2.1 _ miss,part.eq,Finmap.lookup_union_right out,Finmap.lookup_union_right m]

end InitLane

end DCH.Unified.Merger.DisjointCore
