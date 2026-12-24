module

public import DCH.Unified.Merger.FingerTree24SplitJoin.OpenSplice
public import DCH.Unified.Merger.FingerTree24SplitJoin.BoundaryExtract
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

/-- A consecutive part of the forest exposed while descending the pivot path.
Upper levels are closed. Lower levels and items are linked across parts. -/
structure Band (d : ℕ) where
  items : List Item
  level : ℕ → List ℕ
  keys : List ℕ
  weight : ℕ
  stored : Rows → Prop
  localize : ∀ {a b}, stored a → (∀ i ∈ keys, b.lookup i = a.lookup i) → stored b
  items_mem : ∀ x ∈ items.map Item.addr, x ∈ keys
  level_mem : ∀ i x, x ∈ level i → x ∈ keys
  size : keys.length ≤ 2 * items.length

namespace Band
variable {d h : ℕ} {a b f : Rows}

def tree (d : ℕ) (v : NTree h) : Band d where
  items := v.inOrder
  level := fun i => v.levelAt i
  keys := v.allAddrs
  weight := v.credit
  stored a := v.NodesStored a v.rootAddr ∧ ∀ i > d, DLLAt a (v.levelAt i)
  localize := by
    rintro a b ⟨ns,dl⟩ eq
    exact ⟨ns.congr (fun _ hx => agreeStruct_of_lookup_eq (eq _ hx)),fun i hi =>
      dllAt_of_lookup_eq_on (dl i hi) fun _ hx => eq _ (List.mem_append_right _ (node_mem hx))⟩
  items_mem _ hx := List.mem_append_left _ hx
  level_mem _ _ hx := List.mem_append_right _ (node_mem hx)
  size := by
    have le := v.nodeCount_le_inOrder
    simp [NTree.allAddrs,NTree.allItemAddrs,NTree.allNodeAddrs_length]; omega

def single (d : ℕ) (m : Item) : Band d where
  items := [m]
  level _ := []
  keys := [m.addr]
  weight := 0
  stored a := ∃ p, ItemStored a p m
  localize := fun ho eq => ho.imp fun _ hi => hi.congr (agreeStruct_of_lookup_eq (eq _ (by simp)))
  items_mem := by simp
  level_mem := by simp
  size := by simp

def empty (d : ℕ) : Band d where
  items := []
  level _ := []
  keys := []
  weight := 0
  stored _ := True
  localize := by simp
  items_mem := by simp
  level_mem := by simp
  size := by simp

def append (x y : Band d) : Band d where
  items := x.items ++ y.items
  level i := x.level i ++ y.level i
  keys := x.keys ++ y.keys
  weight := x.weight + y.weight
  stored a := x.stored a ∧ y.stored a
  localize := fun st eq =>
    ⟨x.localize st.1 (fun _ hx => eq _ (List.mem_append_left _ hx)),
      y.localize st.2 (fun _ hx => eq _ (List.mem_append_right _ hx))⟩
  items_mem := by
    simp only [List.map_append,List.mem_append]
    exact fun i h => h.imp (x.items_mem i) (y.items_mem i)
  level_mem := by
    simp only [List.mem_append]
    exact fun i z h => h.imp (x.level_mem i z) (y.level_mem i z)
  size := by
    have := x.size; have := y.size
    simp only [List.length_append]; omega

instance : Append (Band d) := ⟨append⟩

variable (x y z : Band d)

@[simp] theorem items_append : (x ++ y).items = x.items ++ y.items := rfl
@[simp] theorem level_append (i : ℕ) : (x ++ y).level i = x.level i ++ y.level i := rfl
@[simp] theorem keys_append : (x ++ y).keys = x.keys ++ y.keys := rfl
@[simp] theorem weight_append : (x ++ y).weight = x.weight + y.weight := rfl
@[simp] theorem stored_append : (x ++ y).stored a ↔ x.stored a ∧ y.stored a := Iff.rfl

@[ext] theorem ext {x y : Band d} (it : x.items = y.items) (lv : ∀ i, x.level i = y.level i)
    (ke : x.keys = y.keys) (wt : x.weight = y.weight) (st : ∀ a, x.stored a ↔ y.stored a) : x = y := by
  have lev := funext lv
  have sto := funext (fun a => propext (st a))
  cases x; cases y; dsimp at it lev ke wt sto; subst_vars; rfl

theorem assoc : x ++ y ++ z = x ++ (y ++ z) := by
  apply ext <;> simp [List.append_assoc,Nat.add_assoc,and_assoc]

@[simp] theorem empty_append : empty d ++ x = x := by apply ext <;> simp [empty]
@[simp] theorem append_empty : x ++ empty d = x := by apply ext <;> simp [empty]

structure Live (x : Band d) (a : Rows) : Prop where
  keys : a.keys = x.keys.toFinset
  nd : x.keys.Nodup
  sorted : List.Pairwise (· < ·) (x.items.map Item.key)
  stored : x.stored a
  items : DLLAt a (x.items.map Item.addr)
  levels : ∀ i ≤ d, DLLAt a (x.level i)

theorem Live.card {x : Band d} (h : x.Live a) : a.keys.card ≤ 2 * x.items.length := by
  rw [h.keys,List.toFinset_card_of_nodup h.nd]
  exact x.size

end Band
