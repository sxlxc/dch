module
public import DCH.Unified.Merger.DisjointCoreCreate.MarkProof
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

open Relabel (loc data cut)
namespace Mark
variable {x : Data} {ws : Writes} {v : Loc} {c : Cut} {b : Bool} {h : Heap}
  {i u : ℕ} {j : Fin 10} {r : Row}

theorem target (lk : (applyWrites h ws).lookup i = some r) (ptr : r j = .ptr u) :
    (∃ v c, (v,c) ∈ ws ∧ u = c.addr) ∨ ∃ q, h.lookup i = some q ∧ q j = .ptr u := by
  induction ws generalizing h with
  | nil => exact .inr ⟨_,lk,ptr⟩
  | cons z ws ih =>
    obtain ⟨v,c⟩ := z
    rcases ih (h:=stamp h v c) lk with ⟨a,b,m,e⟩|⟨q,k,p⟩
    · exact .inl ⟨a,b,.tail _ m,e⟩
    by_cases e : i = v.addr
    · subst i
      have m := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some k)
      rw [stamp,updField_keys] at m
      obtain ⟨a,d⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp m)
      rw [stamp,updField_lookup_self _ _ d] at k
      obtain rfl := Option.some.inj k.symm
      by_cases n : j = 7
      · rw [n,Function.update_self] at p
        exact .inl ⟨_,_,List.mem_cons_self,Word.ptr.inj p.symm⟩
      rw [Function.update_of_ne n] at p;exact .inr ⟨_,d,p⟩
    rw [stamp,updField_lookup_ne _ _ (by simpa using Ne.symm e)] at k
    exact .inr ⟨_,k,p⟩

theorem Plan.assemble (a : Plan x ws) (p : Assembled x h)
    (nil : ∀ b, x.archive b = []) (clean : ∀ v ∈ x.all, v.incident = none ∧ v.shortcut = none) :
    Assembled (data (links ws) x) (applyWrites h ws) := by
  let y := data (links ws) x
  let g := applyWrites h ws
  have inv_ : Inventory g y.bodyIds := Inventory.from_keys
    (by rw [Relabel.body,sameKeys,p.cover]) (by rw [Relabel.body];exact p.unique)
  have edited := a.edited p (fun v m => (clean v m).2)
  have lanes := Relabel.lane edited p
  have empty : ∀ b, y.archive b = [] := nil
  have res (b : Bool) : Resident y g b := by constructor <;> simp [empty]
  refine ⟨lanes,res,inv_.simple,inv_.keys,Reown.partition inv_ lanes (Reown.vacant empty),
    ?_,?_,?_,a.shortcut p,?_,?_⟩
  · rw [Relabel.all];exact List.map_subset _ p.hull
  · rw [Relabel.hull];exact p.simple
  · rw [Relabel.all]
    intro v m i hi
    obtain ⟨q,n,rfl⟩ := List.mem_map.mp m
    change q.incident = some i at hi
    rw [(clean q n).1] at hi;contradiction
  · intro i r lk j u ptr
    rw [sameKeys,Relabel.all]
    rcases target lk ptr with ⟨v,c,m,rfl⟩|⟨q,k,e⟩
    · obtain ⟨_,n⟩ := a.mem p m
      obtain ⟨z,hz,rfl⟩ := List.mem_iff_getElem.mp n
      exact .inl (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some
        ((p.lanes v.side).cut z hz).2.2))
    rcases p.targets _ _ k _ _ e with hit|⟨v,m,f,d,r⟩
    · exact .inl hit
    exact .inr ⟨_,List.mem_map_of_mem m,f,d,r⟩
  intro j u e
  rw [Relabel.header] at e
  rw [sameKeys];exact p.heads _ _ e

end Mark
end DCH.Unified.Merger.DisjointCoreCreate
