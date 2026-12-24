module

public import DCH.Unified.Merger.FingerTree24SplitJoin.ExtendWing
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

theorem interItems {α : Type} (cs : List (List α)) (xs : List α) (len : cs.length = xs.length + 1) :
    xs.Sublist (interleave cs xs) := by
  induction xs generalizing cs with
  | nil => simp
  | cons x xs ih =>
    cases cs with
    | nil => simp at len
    | cons c cs =>
      have sub := (ih cs (by simpa using len)).cons_cons x
      rw [interleave,List.append_assoc,List.singleton_append]
      exact sub.trans (List.sublist_append_right _ _)

variable {d : ℕ} {side : Bool} {l r : Wing} {m : Item} {a : Rows} {v : NTree (d+1)}

def Selects (v : NTree (d+1)) (m : Item) (side : Bool) :=
  ∃ x, v.items.head? = some x ∧ (side = false ↔ x.key < m.key)

theorem RootParts.split_key (e : RootParts side v)
    (sorted : List.Pairwise (· < ·) (v.inOrder.map Item.key)) (ok : Selects v m side) :
    if side then m.key ≤ e.sep.key else e.sep.key < m.key := by
  obtain ⟨x,hx,key⟩ := ok
  have sl := e.slot
  cases side
  · obtain rfl := Option.some.inj (hx.symm.trans sl)
    exact key.mp rfl
  have le : m.key ≤ x.key := le_of_not_gt (fun h => Bool.noConfusion (key.mpr h))
  have sort := sorted.sublist ((interItems (v.children.map NTree.inOrder) v.items
    (by simp [v.hlen])).map Item.key)
  obtain ⟨xs,eq⟩ := List.head?_eq_some_iff.mp hx
  rw [eq] at sort sl
  cases xs with
  | nil =>
    have : x = e.sep := Option.some.inj sl
    exact this ▸ le
  | cons y ys =>
    have mem : e.sep ∈ y :: ys := List.mem_of_getLast? (by simpa using sl)
    exact le.trans (le_of_lt ((List.pairwise_cons.mp sort).1 _ (List.mem_map_of_mem mem)))

def chosen (side : Bool) (l r : Wing) := if side then r else l

namespace RootParts
variable (e : RootParts side v)

def outside (l r : Wing) : Band d :=
  if side then l.band d false ++ Band.tree d e.rest ++ Band.single d e.sep
  else Band.single d e.sep ++ Band.tree d e.rest ++ r.band d true

theorem reassoc (l r : Wing) :
    l.band d false ++ e.band ++ r.band d true =
      beside side (beside side ((chosen side l r).band d side) (Band.tree d e.piece)) (e.outside l r) := by
  cases side <;> simp [band,Band.triple,beside,chosen,outside,Band.assoc]

def newL {H : ℕ} (l : Wing) (t : NTree H) := if side then l else Wing.full t e.sep
def newR {H : ℕ} (r : Wing) (t : NTree H) := if side then Wing.full t e.sep else r

theorem regroup {H : ℕ} (l r : Wing) (t : NTree H) :
    beside side (Band.tree d t) (e.outside l r) = forest d (e.newL l t) e.rest (e.newR r t) := by
  cases side <;> simp [beside,outside,forest,newL,newR,Wing.band,Band.assoc]

theorem progress {H : ℕ} {t : NTree H}
    (ord : t.inOrder = beside side ((chosen side l r).items side) e.piece.inOrder) :
    contents (e.newL l t) e.rest (e.newR r t) = contents l v r := by
  unfold contents
  rw [e.order]
  cases side <;> simp [newL,newR,Wing.items,atEnd,ord,beside,chosen,sequenceOf,List.append_assoc]

theorem bounds {H : ℕ} {t : NTree H}
    (ord : t.inOrder = beside side ((chosen side l r).items side) e.piece.inOrder)
    (sc : Scene d l v r m a) (ok : Selects v m side) :
    (e.newL l t).bound false m ∧ (e.newR r t).bound true m := by
  have st := sc.live.sorted
  rw [forest_items,contents,List.map_append,List.pairwise_append,List.map_append,List.pairwise_append] at st
  have own := st.1.2.1
  have key := e.split_key own ok
  rw [e.order] at own
  cases side
  · simp only [Bool.false_eq_true,↓reduceIte,sequenceOf,List.map_append,List.pairwise_append] at own key
    refine ⟨?_,sc.high⟩
    intro x hx
    simp [newL,Wing.items,atEnd,ord,chosen,beside] at hx
    rcases hx with h|h|rfl
    · exact sc.low x h
    · exact lt_trans (own.1.2.2 _ (List.mem_map_of_mem h) _ (by simp)) key
    · exact key
  · simp only [↓reduceIte,sequenceOf,List.map_append,List.pairwise_append] at own key
    refine ⟨sc.low,?_⟩
    intro x hx
    simp [newR,Wing.items,atEnd,ord,chosen,beside] at hx
    rcases hx with rfl|h|h
    · exact key
    · exact key.trans (le_of_lt (own.2.2 _ (by simp) _ (List.mem_map_of_mem h)))
    · exact sc.high x h

end RootParts
