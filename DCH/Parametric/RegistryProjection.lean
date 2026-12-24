module

public import DCH.Parametric.RelabeledHeap
public import DCH.IntervalTree.SecondaryBatch
import all Batteries.Recycling.RBTree.Basic
import all Batteries.Recycling.RBTree.Depth
import Mathlib.Tactic

/-! Relabel the real secondary's red-black membership dictionary without
altering a comparison, rotation, deletion branch or measured cost. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Relabel
open Columns Columns.Dictionary Cslib.Algorithms.Lean RBTree RBNode IntervalTree
open scoped Classical

theorem compare_key (e : Key ↪o Key) (p q : Key) : compare (e p) (e q)=compare p q := by
  cases h : compare p q with
  | lt => exact compare_lt_iff_lt.mpr (e.strictMono (compare_lt_iff_lt.mp h))
  | gt => exact compare_gt_iff_gt.mpr (e.strictMono (compare_gt_iff_gt.mp h))
  | eq => exact compare_eq_iff_eq.mpr (congrArg e (compare_eq_iff_eq.mp h))

variable {α β : Type*}

@[simp] theorem map_black (f : α→β) (t : RBNode α) : (t.map f).isBlack=t.isBlack := by cases t <;> rfl
@[simp] theorem map_red (f : α→β) (t : RBNode α) : (t.map f).isRed=t.isRed := by cases t <;> rfl
@[simp] theorem map_setBlack (f : α→β) (t : RBNode α) : (t.map f).setBlack=t.setBlack.map f := by cases t <;> rfl
@[simp] theorem map_setRed (f : α→β) (t : RBNode α) : (t.map f).setRed=t.setRed.map f := by cases t <;> rfl
@[simp] theorem size_map (f : α→β) (t : RBNode α) : (t.map f).size=t.size := by induction t <;> simp_all [RBNode.map]

@[simp] theorem map_balance1 (f : α→β) (l : RBNode α) (x : α) (r : RBNode α) :
    balance1 (l.map f) (f x) (r.map f)=(balance1 l x r).map f := by
  cases l with
  | nil => rfl
  | node c a v b => cases c <;> first | rfl | (cases a <;> cases b <;> (try casesm* RBColor) <;> rfl)

@[simp] theorem map_balance2 (f : α→β) (l : RBNode α) (x : α) (r : RBNode α) :
    balance2 (l.map f) (f x) (r.map f)=(balance2 l x r).map f := by
  cases r with
  | nil => rfl
  | node c a v b => cases c <;> first | rfl | (cases a <;> cases b <;> (try casesm* RBColor) <;> rfl)

@[simp] theorem map_balLeft (f : α→β) (l : RBNode α) (x : α) (r : RBNode α) :
    balLeft (l.map f) (f x) (r.map f)=(balLeft l x r).map f := by
  cases l <;> cases r with
  | nil => (try casesm* RBColor) <;> rfl
  | node color a v b =>
    (try casesm* RBColor) <;> cases a <;> (try casesm* RBColor) <;>
      first | rfl | simp [balLeft,RBNode.map,←map_balance2,←map_setRed]

@[simp] theorem map_balRight (f : α→β) (l : RBNode α) (x : α) (r : RBNode α) :
    balRight (l.map f) (f x) (r.map f)=(balRight l x r).map f := by
  cases r <;> cases l with
  | nil => (try casesm* RBColor) <;> rfl
  | node color a v b =>
    (try casesm* RBColor) <;> cases b <;> (try casesm* RBColor) <;>
      first | rfl | simp [balRight,RBNode.map,←map_balance1,←map_setRed]

theorem ins_map (e : Key ↪o Key) (v : Key) (t : Store) :
    Tree.ins compare (e v) (t.map e) = ((Tree.ins compare v t).1.map e,(Tree.ins compare v t).2) := by
  induction t with
  | nil => rfl
  | node c l x r il ir =>
    cases c <;> cases h : compare v x <;> simp [Tree.ins,RBNode.map,compare_key,h,il,ir]

theorem insert_map (e : Key ↪o Key) (v : Key) (t : Store) :
    Tree.insert compare (e v) (t.map e)=((Tree.insert compare v t).1.map e,(Tree.insert compare v t).2) := by
  simp only [Tree.insert,ins_map,map_red]
  by_cases c : t.isRed=RBColor.red <;> simp [c]

theorem splice_map (f : α→β) (l r : RBNode α) :
    Tree.splice (l.map f) (r.map f)=((Tree.splice l r).1.map f,(Tree.splice l r).2) := by
  induction l,r using Tree.splice.induct with
  | case1 u => rw [Tree.splice.eq_def,Tree.splice.eq_def]; rfl
  | case2 u ne => cases u with
    | nil => contradiction
    | node c l x r => rw [Tree.splice.eq_def,Tree.splice.eq_def]; rfl
  | case3 a x b c y d next n eq ih | case4 a x b c y d next n eq ih =>
    rw [Tree.splice.eq_def,Tree.splice.eq_def]
    rw [eq] at ih
    cases next with
    | nil => simp [RBNode.map,ih,eq,←map_balLeft]
    | node col l z r => cases col <;> simp [RBNode.map,ih,eq,←map_balLeft]
  | case5 l v r b x c next n eq ih | case6 b x c l v r next n eq ih =>
    rw [Tree.splice.eq_def,Tree.splice.eq_def]
    simp only [RBNode.map] at ih ⊢; rw [eq] at ih; simp [ih,eq]

theorem del_map (e : Key ↪o Key) (v : Key) (t : Store) :
    Tree.del (compare (e v)) (t.map e) = ((Tree.del (compare v) t).1.map e,(Tree.del (compare v) t).2) := by
  induction t with
  | nil => rfl
  | node c l x r il ir =>
    cases h : compare v x <;> simp only [RBNode.map,Tree.del,compare_key,h,il,ir,map_black,splice_map] <;>
      (split <;> simp [RBNode.map])

theorem erase_map (e : Key ↪o Key) (v : Key) (t : Store) :
    Tree.erase (compare (e v)) (t.map e)=((Tree.erase (compare v) t).1.map e,(Tree.erase (compare v) t).2) := by
  simp [Tree.erase,del_map]

theorem lookup_map (e : Key ↪o Key) (v : Key) (t : Store) :
    SecondaryStore.lookup (e v) (t.map e)=⟨(SecondaryStore.lookup v t).ret.map e,(SecondaryStore.lookup v t).time⟩ := by
  induction t with
  | nil => rfl
  | node c l x r il ir => cases h : compare v x <;> simp [RBNode.map,SecondaryStore.lookup,compare_key,h,il,ir]

theorem collect_map (e : Key ↪o Key) (t : Store) (tail : List Point) :
    SecondaryStore.collect (t.map e) (tail.map (point e)) =
    ⟨(SecondaryStore.collect t tail).ret.map (point e),(SecondaryStore.collect t tail).time⟩ := by
  induction t generalizing tail with
  | nil => rfl
  | node c l x r il ir =>
    simp only [RBNode.map,SecondaryStore.collect,ir]
    have eq := il (ofLex x :: (SecondaryStore.collect r tail).ret)
    simp only [List.map_cons] at eq
    change SecondaryStore.collect (l.map e) (ofLex (e x)::_) = _ at eq
    rw [eq]

end DCH.Parametric.Relabel
