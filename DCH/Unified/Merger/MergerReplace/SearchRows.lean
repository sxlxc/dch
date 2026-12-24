module

public import DCH.Unified.Merger.MergerReplace.Forest
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerReplace
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step Item)
open Splitter (physSplitter firstPtr lastPtr OpenShape)
open scoped Classical

namespace Search
open MergerBands

def front (ads : List ℕ) := Arena.front ads .nil
def back (ads : List ℕ) := front ads.reverse

def atAddr (ads : List ℕ) (i : ℕ) := ads[i]?.getD 0

def bypass (n i : ℕ) (forward : Bool) : Option ℕ :=
  if forward then if i = 0 then some (n-1) else none
  else if i+1 = n then some 0 else none

def node (xs : List TaggedPoint) (i : ℕ) : TaggedPoint :=
  xs[i]?.getD ⟨(0,0),.left⟩

def model (xs : List TaggedPoint) : SymbolicBridgeSearch.SymSearchChain :=
  ⟨xs.length,fun i => ⟨if i = 0 then none else some (node xs (i-1)), node xs i,
    if i+1 = xs.length then none else some (node xs (i+1))⟩⟩

def row (v : Row) (p : TaggedPoint) (prev next first last : Word) (n : ℕ) : Row :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update (Function.update
      v 0 (.scalar p.pt.1)) 1 (.scalar p.pt.2)) 2 (.scalar p.tag.code)) 3 prev)
    4 next) 5 (.scalar n)) 6 (if next = .nil then first else .nil))
    7 (if prev = .nil then last else .nil)) 8 .nil) 9 .nil

def Path (h : Rows 10) (first last : Word) :
    Word → ℕ → List TaggedPoint → List ℕ → Prop
  | _, _, [], [] => True
  | prev, n, p::ps, i::is =>
      (∃ v, h.lookup i = some (row v p prev (front is) first last n)) ∧
      Path h first last (.ptr i) (n+1) ps is
  | _, _, _, _ => False

structure Chain (h : Rows 10) (xs : List TaggedPoint) (ads : List ℕ) : Prop where
  keys : h.keys = ads.toFinset
  nd : ads.Nodup
  len : ads.length = xs.length
  path : Path h (front ads) (back ads) .nil 0 xs ads

variable {h : Rows 10} {first last prev : Word} {xs : List TaggedPoint}
    {ads : List ℕ} {n : ℕ}

theorem Path.spine (a : Path h first last prev n xs ads) :
    Spine 4 h (front ads) ads := by
  induction xs generalizing ads prev n with
  | nil => cases ads with | nil => rfl | cons => contradiction
  | cons p ps ih =>
    cases ads with
    | nil => contradiction
    | cons i is =>
      obtain ⟨⟨v,lk⟩,tail⟩ := a
      exact ⟨rfl,_,lk,by simpa [row] using ih tail⟩

theorem Path.read (a : Path h first last prev n xs ads)
    (len : ads.length = xs.length) (i : ℕ) (hi : i < xs.length) :
    ∃ v, h.lookup (atAddr ads i) = some (row v (node xs i)
      (if i = 0 then prev else .ptr (atAddr ads (i-1)))
      (if i+1 = xs.length then .nil else .ptr (atAddr ads (i+1))) first last (n+i)) := by
  induction xs generalizing i ads prev n with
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

theorem first_eq (a : ads ≠ []) : front ads = .ptr (atAddr ads 0) := by
  cases ads with | nil => contradiction | cons => rfl

theorem last_eq (a : ads ≠ []) : back ads = .ptr (atAddr ads (ads.length-1)) := by
  have e := first_eq (ads:=ads.reverse) (by simp [a])
  rw [back,e,atAddr,atAddr,List.getElem?_reverse (List.length_pos_of_ne_nil a)]
  simp

theorem Chain.stored (a : Chain h xs ads) :
    SymbolicBridgeSearch.SearchChainStored h (atAddr ads) (model xs) (bypass xs.length) := by
  refine ⟨?_,fun _ _ => rfl,fun _ _ => rfl,?_⟩
  · intro i hi
    change i < xs.length at hi
    have ne : ads ≠ [] := List.ne_nil_of_length_pos (by rw [a.len];omega)
    obtain ⟨v,lk⟩ := a.path.read a.len i hi
    rw [Nat.zero_add] at lk
    refine ⟨_,lk,?_⟩
    simp +decide [row,model,bypass,first_eq ne,last_eq ne,a.len]
    by_cases end_ : i+1 = xs.length <;> simp [end_] <;> by_cases left : i = 0 <;> simp [left]
  intro i hi dir j e
  change i < xs.length at hi
  change j < xs.length
  cases dir <;> simp [bypass] at e <;> omega

theorem Chain.safe (a : Chain h xs ads) : Pointers h h.keys := by
  intro i r lk f j ptr
  have m : i ∈ h.keys := Finmap.mem_of_lookup_eq_some lk
  rw [a.keys,List.mem_toFinset] at m ⊢
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp m
  have ne := List.ne_nil_of_length_pos (show 0 < ads.length by omega)
  have mem (i) (lt : i < ads.length) : atAddr ads i ∈ ads := by
    simp [atAddr,List.getElem?_eq_getElem lt]
  obtain ⟨v,l⟩ := a.path.read a.len k (by have := a.len; omega)
  rw [show atAddr ads k = ads[k] by simp [atAddr,hk]] at l
  obtain rfl := Option.some.inj (lk.symm.trans l)
  rw [first_eq ne,last_eq ne] at ptr
  fin_cases f <;> simp +decide [row] at ptr <;> split_ifs at ptr <;>
    simp at ptr <;> subst j <;> apply mem <;> have := a.len <;> omega

end Search

end DCH.Unified.Merger.MergerReplace
