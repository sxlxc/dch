module

public import DCH.Parametric.NavigationSpliceRepack
import Mathlib.Tactic

/-! The mutable child-list position selected by a record-key page search,
and the ordinary store produced by a child split below capacity. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationRepairFocus
open BTree
open NavigationTraversal (Canonical)
open PageCollectMachine (items)
open scoped Classical

def prior {α : Type} : List (RecordKeys.Page.Frame α) → List (RecordKeys.Item α)
  | [] => []
  | .left _::fs => prior fs
  | .right l::fs => prior fs++items l

def following {α : Type} : List (RecordKeys.Page.Frame α) → List (RecordKeys.Item α)
  | [] => []
  | .left r::fs => items r++following fs
  | .right _::fs => following fs

theorem close_items {α : Type} (fs : List (RecordKeys.Page.Frame α)) (p : RecordKeys.Page α) :
    items (RecordKeys.Page.close fs p).ret=prior fs++items p++following fs := by
  induction fs generalizing p with
  | nil => simp [RecordKeys.Page.close,prior,following]
  | cons f fs ih =>
    cases f <;> simp [RecordKeys.Page.close,RecordKeys.Page.Frame.enclose,prior,following,ih,RecordKeys.Page.link,items,List.append_assoc]

theorem reconstruct {α : Type} (x : Key) {p : RecordKeys.Page α} (good : Canonical p) (fs : List (RecordKeys.Page.Frame α)) :
    let site := (RecordKeys.Page.seek x p fs).ret.1
    (RecordKeys.Page.close site.path (.tip site.entry)).ret=(RecordKeys.Page.close fs p).ret := by
  induction good generalizing fs with
  | tip => rfl
  | @link l r _ _ il ir =>
    simp only [RecordKeys.Page.link,RecordKeys.Page.seek]
    split
    · exact il (.left r::fs)
    · exact ir (.right l::fs)

theorem edit_order {α : Type} (x : Key) (st : RecordKeys.Store α) (good : Canonical st.dir) (a b : RecordKeys.Item α) :
    let site := (RecordKeys.Page.seek x st.dir []).ret.1
    items st.dir=prior site.path++site.entry::following site.path ∧
      PageOverflowMachine.editedItems site a b=prior site.path++a::b::following site.path := by
  let site := (RecordKeys.Page.seek x st.dir []).ret.1
  have selected : (RecordKeys.Page.close site.path (.tip site.entry)).ret=st.dir := reconstruct x good []
  constructor
  · have eq := close_items site.path (.tip site.entry)
    rw [selected] at eq;simpa [items,List.append_assoc] using eq
  · simp only [PageOverflowMachine.editedItems,PageCollectMachine.collect_items,List.append_nil,close_items,
      RecordKeys.Page.link,items,List.nil_append,List.append_assoc,List.cons_append]

theorem fits {α : Type} (g : ℕ) (st : RecordKeys.Store α) (f : RecordKeys.Page.Focus α) (a b : RecordKeys.Item α)
    (room : st.arity<2*g) : (st.repair g f (.two a b)).ret=.one (RecordKeys.Store.pack a (prior f.path++a::b::following f.path) (st.arity+1)).ret := by
  simp only [RecordKeys.Store.repair,ite_eq_left room,PageCollectMachine.collect_items,List.append_nil,close_items,RecordKeys.Page.link,
    items,List.nil_append,List.append_assoc,List.cons_append]

theorem overflow {α : Type} (g : ℕ) (st : RecordKeys.Store α) (f : RecordKeys.Page.Focus α) (a b : RecordKeys.Item α)
    (full : 2*g≤st.arity) : let xs := prior f.path++a::b::following f.path
      (st.repair g f (.two a b)).ret=.two (RecordKeys.Store.pack a (xs.take g) g).ret (RecordKeys.Store.pack b (xs.drop g) (st.arity+1-g)).ret := by
  simp only [RecordKeys.Store.repair,ite_eq_right (Nat.not_lt.mpr full),PageCollectMachine.collect_items,List.append_nil,close_items,RecordKeys.Page.link,
    items,List.nil_append,List.append_assoc,List.cons_append]

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationRepairFocus
