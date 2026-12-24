module

public import DCH.Unified.Merger.MergerReplace.SearchRows
public import DCH.Unified.Merger.PointerBridgeSearch.Storage
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Link
open PointerBridgeSearch

def Reciprocal (n : ℕ) (j : Links) : Prop :=
  ∀ i < n, ∀ d t, j i d = some t → j t (!d) = some i

theorem initial_reciprocal (n : ℕ) : Reciprocal n (Search.bypass n) := by
  intro i hi d t e
  cases d <;> simp [Search.bypass] at e ⊢ <;> omega

end Link

namespace Bypass
open MergerReplace.Search (atAddr node model front back first_eq last_eq bypass)
open PointerBridgeSearch

/-- The search rows own exactly the cells reached by the forward sweep.
The bypass targets may change independently of the adjacency links. -/
structure Chain (h : Rows 10) (xs : List TaggedPoint) (ads : List ℕ) : Prop where
  keys : h.keys = ads.toFinset
  nd : ads.Nodup
  len : ads.length = xs.length
  spine : Spine 4 h (front ads) ads
  stored : ∃ jump, PtrChainStored h (atAddr ads) (model xs) jump

structure Paired (h : Rows 10) (xs : List TaggedPoint) (ads : List ℕ) : Prop
    extends Chain h xs ads where
  arcs : ∃ j, PtrChainStored h (atAddr ads) (model xs) j ∧ Link.Reciprocal xs.length j

def row (v : Row) (p : TaggedPoint) (prev next first last : Word) : Row :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update (Function.update
      v 0 (.scalar p.pt.1)) 1 (.scalar p.pt.2)) 2 (.scalar p.tag.code)) 3 prev)
    4 next) 5 (if next = .nil then first else .nil))
    6 (if prev = .nil then last else .nil)) 7 .nil) 8 .nil) 9 .nil

def Path (h : Rows 10) (first last : Word) :
    Word → List TaggedPoint → List ℕ → Prop
  | _, [], [] => True
  | prev, p::ps, i::is =>
      (∃ v, h.lookup i = some (row v p prev (front is) first last)) ∧
      Path h first last (.ptr i) ps is
  | _, _, _ => False

variable {h : Rows 10} {first last prev : Word} {xs : List TaggedPoint}
    {ads : List ℕ}

theorem Path.spine (a : Path h first last prev xs ads) :
    Spine 4 h (front ads) ads := by
  induction xs generalizing ads prev with
  | nil => cases ads with | nil => rfl | cons => contradiction
  | cons p ps ih =>
    cases ads with
    | nil => contradiction
    | cons i is =>
      obtain ⟨⟨v,lk⟩,tail⟩ := a
      exact ⟨rfl,_,lk,by simpa [row] using ih tail⟩

theorem Path.read (a : Path h first last prev xs ads)
    (len : ads.length = xs.length) (i : ℕ) (hi : i < xs.length) :
    ∃ v, h.lookup (atAddr ads i) = some (row v (node xs i)
      (if i = 0 then prev else .ptr (atAddr ads (i-1)))
      (if i+1 = xs.length then .nil else .ptr (atAddr ads (i+1))) first last) := by
  induction xs generalizing i ads prev with
  | nil => simp at hi
  | cons p ps ih =>
    cases ads with
    | nil => contradiction
    | cons j js =>
      obtain ⟨⟨v,lk⟩,tail⟩ := a
      have l := Nat.succ.inj len
      cases i with
      | zero =>
        refine ⟨v,?_⟩
        cases js <;> simp [← l,node,atAddr] <;> exact lk
      | succ i =>
        obtain ⟨u,rd⟩ := ih tail l i (Nat.lt_of_succ_lt_succ hi)
        refine ⟨u,?_⟩
        cases i <;> simpa [node,atAddr,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,eq_comm] using rd


theorem ofPath (keys : h.keys = ads.toFinset) (nd : ads.Nodup) (len : ads.length = xs.length)
    (path : Path h (front ads) (back ads) .nil xs ads) (wide : 2 ≤ xs.length) :
    Paired h xs ads := by
  suffices cert : PtrChainStored h (atAddr ads) (model xs) (bypass xs.length) from
    ⟨⟨keys,nd,len,path.spine,_,cert⟩,_,cert,Link.initial_reciprocal _⟩
  refine ⟨⟨?_,fun _ _ => rfl,fun _ _ => rfl,?_⟩,?_⟩
  · intro i hi j hj eq
    change i < xs.length at hi
    change j < xs.length at hj
    have li : i < ads.length := by omega
    have lj : j < ads.length := by omega
    simp only [atAddr,List.getElem?_eq_getElem li,List.getElem?_eq_getElem lj,Option.getD_some] at eq
    exact nd.getElem_inj_iff.mp eq
  · intro i hi d j e
    change i < xs.length at hi
    change j < xs.length ∧ _
    cases d <;> simp [bypass] at e ⊢ <;> omega
  intro i hi
  obtain ⟨v,lk⟩ := path.read len i hi
  have ne : ads ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [lk,first_eq ne,last_eq ne,len]
  congr 1
  funext f
  fin_cases f <;> simp +decide [row,ptrRow,model,bypass,linkWord] <;>
    split_ifs <;> first | rfl | simp_all

theorem Chain.card (a : Chain h xs ads) : h.keys.card = xs.length := by
  rw [a.keys,List.toFinset_card_of_nodup a.nd,a.len]

end Bypass

end DCH.Unified.Merger.PhysMergerImpl
