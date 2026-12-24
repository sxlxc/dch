module

public import DCH.Parametric.NavigationTraversal
import Mathlib.Tactic

/-! The ordinary directories created by page packing and repair have
exactly the shape and historical extrema required by navigation replay. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationCanonical
open BTree
open NavigationTraversal (Canonical)
open PageCollectMachine (items)
open PageEditMachine (sibling)

private theorem pairs {α : Type} (xs : List (RecordKeys.Page α)) (all_ : ∀p∈xs,Canonical p) :
    ∀p∈(RecordKeys.Page.pairs xs).ret,Canonical p := by
  induction xs using RecordKeys.Page.pairs.induct with
  | case1 => simp [RecordKeys.Page.pairs]
  | case2 a => simpa [RecordKeys.Page.pairs] using all_
  | case3 a b xs ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl|tail
    · exact .link (all_ _ (by simp)) (all_ _ (by simp))
    · exact ih (fun q h => all_ q (by simp [h])) p tail

private theorem collapse {α : Type} (fallback : RecordKeys.Page α) (xs : List (RecordKeys.Page α))
    (fb : Canonical fallback) (all_ : ∀p∈xs,Canonical p) : Canonical (RecordKeys.Page.collapse fallback xs).ret := by
  induction xs using RecordKeys.Page.collapse.induct fallback with
  | case1 => simpa [RecordKeys.Page.collapse] using fb
  | case2 a => simpa [RecordKeys.Page.collapse] using all_ a (by simp)
  | case3 a b xs pass ih => simpa only [RecordKeys.Page.collapse,pass] using ih (pairs _ all_)

theorem pack {α : Type} (fallback : RecordKeys.Item α) (xs : List (RecordKeys.Item α)) (n : ℕ) :
    Canonical (RecordKeys.Store.pack fallback xs n).ret.dir := by
  apply collapse _ _ (.tip fallback)
  intro p hp
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hp
  exact .tip e

def Path {α : Type} (fs : List (RecordKeys.Page.Frame α)) := ∀f∈fs,Canonical (sibling f)

theorem close {α : Type} (fs : List (RecordKeys.Page.Frame α)) (h : Path fs) (p : RecordKeys.Page α) (hp : Canonical p) :
    Canonical (RecordKeys.Page.close fs p).ret := by
  induction fs generalizing p with
  | nil => exact hp
  | cons f fs ih =>
    apply ih (fun f' mem => h f' (List.mem_cons_of_mem f mem))
    cases f with
    | left r => exact .link hp (h _ List.mem_cons_self)
    | right l => exact .link (h _ List.mem_cons_self) hp

theorem seek {α : Type} (x : Key) {p : RecordKeys.Page α} (hp : Canonical p) (fs : List (RecordKeys.Page.Frame α))
    (h : Path fs) : Path (RecordKeys.Page.seek x p fs).ret.1.path := by
  induction hp generalizing fs with
  | tip e => exact h
  | @link l r lc rc il ir =>
    simp only [RecordKeys.Page.link,RecordKeys.Page.seek]
    split
    · apply il;intro f hit
      rcases List.mem_cons.mp hit with rfl|mem
      · exact rc
      · exact h f mem
    · apply ir;intro f hit
      rcases List.mem_cons.mp hit with rfl|mem
      · exact lc
      · exact h f mem

def All {α : Type} : Growth (RecordKeys.Store α) → Prop
  | .one a => Canonical a.dir
  | .two a b => Canonical a.dir ∧ Canonical b.dir

theorem repair {α : Type} (g : ℕ) (st : RecordKeys.Store α) (site : RecordKeys.Page.Focus α) (z : Growth (RecordKeys.Item α))
    (path : Path site.path) : All (st.repair g site z).ret := by
  cases z with
  | one a => exact close _ path _ (.tip a)
  | two a b =>
    simp only [RecordKeys.Store.repair]
    split
    · exact pack ..
    · exact ⟨pack ..,pack ..⟩

private theorem pairs_items {α : Type} (xs : List (RecordKeys.Page α)) :
    (RecordKeys.Page.pairs xs).ret.flatMap items=xs.flatMap items := by
  induction xs using RecordKeys.Page.pairs.induct with
  | case1 | case2 => rfl
  | case3 a b xs ih => simp only [RecordKeys.Page.pairs,List.flatMap_cons,RecordKeys.Page.link,items,ih,List.append_assoc]

private theorem collapse_items {α : Type} (fallback : RecordKeys.Page α) (xs : List (RecordKeys.Page α)) :
    items (RecordKeys.Page.collapse fallback xs).ret=if xs=[] then items fallback else xs.flatMap items := by
  induction xs using RecordKeys.Page.collapse.induct fallback with
  | case1 => simp [RecordKeys.Page.collapse]
  | case2 a => simp [RecordKeys.Page.collapse]
  | case3 a b xs pass ih =>
    have nonempty : pass.ret≠[] := by simp [pass,RecordKeys.Page.pairs]
    rw [ite_eq_right nonempty] at ih
    rw [show (RecordKeys.Page.collapse fallback (a::b::xs)).ret=(RecordKeys.Page.collapse fallback pass.ret).ret by rw [RecordKeys.Page.collapse],ih]
    simpa using pairs_items (a::b::xs)

theorem pack_items {α : Type} (fallback : RecordKeys.Item α) (xs : List (RecordKeys.Item α)) (n : ℕ) :
    items (RecordKeys.Store.pack fallback xs n).ret.dir=if xs=[] then [fallback] else xs := by
  change items (RecordKeys.Page.collapse (.tip fallback) (xs.map RecordKeys.Page.tip)).ret=_
  rw [collapse_items]
  simp [items,List.flatMap_map]

theorem measured {α : Type} (p : RecordKeys.Page α) : NavigationTraversal.count p+2=3*(items p).length := by
  induction p with
  | tip => rfl
  | fork _ _ _ _ l r il ir => simp only [NavigationTraversal.count,items,List.length_append];omega

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationCanonical
