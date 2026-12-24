module
public import DCH.Unified.Merger.DisjointCoreCreate.CutRetire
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

open SymbolicCreate (HeapSub)
open TieBookWrapper (leftRead rightRead)
namespace Cuts

variable {x : Data} {g h k : Heap} {l r : List Cut} {w z : Word} {b : Bool}

theorem lane (p : Lane x h b) {cs : List Cut} (eq : (withCuts x l r).cuts b = cs)
    (tape : Tape g w cs) (inc : HeapSub g h) (_own : ∀ c ∈ cs, OnLane (x.lane b) c) :
    Lane (withCuts x l r) h b := by
  have lk := build_links tape.links tape.rows
  refine ⟨p.cells,p.tagged,?_,?_⟩
  · subst cs
    intro i hi
    obtain ⟨u,v⟩ := tape.points _ (List.getElem_mem hi)
    exact ⟨inc _ _ u,inc _ _ v,inc _ _ (lk.atIndex i hi)⟩
  rw [eq]
  exact lk.chain inc fun _ m => ⟨Cut.tagged (inc _ _ (tape.points _ m).1),
    Cut.tagged (inc _ _ (tape.points _ m).2)⟩

theorem tape_target {cs : List Cut} {i a : ℕ} {r : Row} {j : Fin 10}
    (_p : Assembled x h) (tape : Tape g w cs) (_own : ∀ c ∈ cs, OnLane (x.lane b) c)
    (lk : g.lookup i = some r) (ptr : r j = .ptr a) : a ∈ g.keys ∨ a ∈ h.keys := by
  have hit := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)
  rw [tape.keys,List.mem_toFinset] at hit
  obtain ⟨c,m,pos⟩ := List.mem_flatMap.mp hit
  have key (i) (mi : i ∈ cs.map Cut.addr) : i ∈ g.keys :=
    tape.keys.symm ▸ List.mem_toFinset.mpr ((Cut.addr_sub _).subset mi)
  obtain ⟨l,q⟩ := tape.points _ m
  simp only [Cut.ids,List.mem_cons,List.not_mem_nil,or_false] at pos
  rcases pos with rfl|rfl|rfl
  · obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.mp m
    have row := (build_links tape.links tape.rows).atIndex n hn
    obtain rfl := Option.some.inj (lk.symm.trans row)
    apply Or.inl
    fin_cases j <;> simp [cutRow,tape.blank _ m,noHits,optPtr] at ptr
    · exact ptr ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some l)
    · exact ptr ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some q)
    · exact key _ (List.mem_of_getElem? (opt_eq ptr))
    exact key _ (List.mem_of_mem_take (List.mem_of_getLast? (opt_eq ptr)))
  · obtain rfl := Option.some.inj (lk.symm.trans l)
    exact (Cut.no_ptr ptr).elim
  obtain rfl := Option.some.inj (lk.symm.trans q)
  exact (Cut.no_ptr ptr).elim

end Cuts
end DCH.Unified.Merger.DisjointCoreCreate
