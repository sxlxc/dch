module
public import DCH.Unified.Merger.DisjointCoreCreate.CutOwn
public import DCH.Unified.Merger.DisjointCoreCreate.CutLane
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

open TieBookWrapper (Split leftRead rightRead)
open SymbolicCreate (HeapSub)
namespace Cuts

variable {x : Data} {g h k : Heap} {l r : List Cut} {w z : Word}

theorem restHeads (x : Data) (l r : List Cut) (i : Fin 10) (a : i ≠ 6) (b : i ≠ 7) :
    headerRow (withCuts x l r) i = headerRow x i := by
  fin_cases i <;> first | contradiction | simp [DisjointCore.headerRow,withCuts]

theorem attach (a : Bare x) (p : Assembled x h) (lg : Tape g w l) (rk : Tape k z r)
    (sep : g.Disjoint (k ∪ h)) (dis : k.Disjoint h)
    (L : ∀ c ∈ l, OnLane (x.lane false) c) (R' : ∀ c ∈ r, OnLane (x.lane true) c) :
    Assembled (withCuts x l r) (g ∪ (k ∪ h)) := by
  have inv := newInventory a p lg rk sep dis
  have sub : HeapSub h (g ∪ (k ∪ h)) := fun _ _ e => rightRead sep (rightRead dis e)
  have inc : HeapSub k (g ∪ (k ∪ h)) := fun _ _ e => rightRead sep (leftRead e)
  have lift_ (i : ℕ) (m : i ∈ h.keys) : i ∈ (g ∪ (k ∪ h)).keys := by simp [Finmap.keys_union,m]
  have resident (b : Bool) : Resident (withCuts x l r) (g ∪ (k ∪ h)) b := by
    have nil : (withCuts x l r).archive b = [] := a.sites b
    constructor <;> simp [nil]
  refine ⟨?_,resident,inv.simple,inv.keys,child_owns a p lg rk sep dis,p.hull,p.simple,?_,?_,?_,?_⟩
  · intro b
    cases b
    · exact lane ((p.lanes false).extend sub) rfl lg (fun _ _ => leftRead) L
    exact lane ((p.lanes true).extend sub) rfl rk inc R'
  · intro v m i e;rw [(a.clean _ m).1] at e;contradiction
  · intro v m i e;rw [(a.clean _ m).2] at e;contradiction
  · intro i q lk j u ptr
    by_cases left : i ∈ g
    · rw [Finmap.lookup_union_left left] at lk
      have hit := tape_target p lg L lk ptr
      exact .inl (by simp only [Finmap.keys_union,Finset.mem_union];tauto)
    rw [Finmap.lookup_union_right left] at lk
    by_cases right : i ∈ k
    · rw [Finmap.lookup_union_left right] at lk
      have hit := tape_target p rk R' lk ptr
      exact .inl (by simp only [Finmap.keys_union,Finset.mem_union];tauto)
    rw [Finmap.lookup_union_right right] at lk
    exact (p.targets _ _ lk _ _ ptr).imp (lift_ _) id
  intro j u e
  by_cases left : j = 6
  · subst j
    change front (l.map Cut.addr) = .ptr u at e
    have hit := List.mem_of_head? (opt_eq e)
    have m := (Cut.addr_sub _).subset hit
    simp [Finmap.keys_union,lg.keys,m]
  by_cases right : j = 7
  · subst j
    change front (r.map Cut.addr) = .ptr u at e
    have hit := List.mem_of_head? (opt_eq e)
    have m := (Cut.addr_sub _).subset hit
    simp [Finmap.keys_union,rk.keys,m]
  rw [restHeads _ _ _ j left right] at e
  exact lift_ u (p.heads _ _ e)

end Cuts
end DCH.Unified.Merger.DisjointCoreCreate
