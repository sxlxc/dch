module

public import DCH.Parametric.LiftChunks
import Mathlib.Tactic

/-! A deletion on the lifted envelope emits exactly the lifted local
window. The proof works with either balanced representation of the same
named sequence and derives both exterior points from the chosen focus. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.Lifted
open Kinetic ChainTree IntervalTree JoinDelete
open scoped Classical

def border (f : Point→Point) (b : Border) : Border where
  left := b.left.map (piece f)
  right := b.right.map (piece f)
  prev := b.prev.map (piece f)
  next := b.next.map (piece f)
  leftEdge eq := by have h := b.leftEdge (Option.map_eq_none_iff.mp eq);simp [h]
  rightEdge eq := by have h := b.rightEdge (Option.map_eq_none_iff.mp eq);simp [h]

theorem pre_map (f : Point→Point) (b : Border) : (border f b).pre=b.pre.map (piece f) := by
  simp [Border.pre,border,Option.toList_map]

theorem post_map (f : Point→Point) (b : Border) : (border f b).post=b.post.map (piece f) := by
  simp [Border.post,border,Option.toList_map]

theorem splice_map (f : Point≃Point) (p : Point) (new_ xs : List Point) :
    Merger.splice (f p) (new_.map f) (xs.map f)=(Merger.splice p new_ xs).map f := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases eq : a=p <;> simp [Merger.splice,eq,ih]

theorem optPoints_map (f : Point→Point) (a : Option Piece) : optPoints (a.map (piece f))=(optPoints a).map f := by
  cases a <;> simp [optPoints,piece_points]

def made (h base : ℕ) (b : Border) (c : Piece) (p : Point) (fresh : List Point) :=
  pieces base (packList h (fragment ⟨b.prev,c,b.next⟩ p fresh))

theorem made_map (f : Point≃Point) (h base : ℕ) (b : Border) (c : Piece) (p : Point) (fresh : List Point) :
    made h base (border f b) (piece f c) (f p) (fresh.map f)=(made h base b c p fresh).map (piece f) := by
  simp only [made,border,fragment,optPoints_map,piece_points,splice_map,←List.map_append,pack_map,pieces_map]

structure PatchRep (f : Point→Point) (p q : Patch) : Prop where
  tree : Trees f p.tree q.tree
  retired : q.retired=p.retired.map (piece f)
  born : q.born=p.born.map (piece f)
  left : q.left=p.left.map f
  right : q.right=p.right.map f
  next : q.next=p.next

theorem window {s : Catalog.Tree} {b : Border} {c : Piece} {p : Point}
    (parts : sequence s=b.pre++c::b.post) (present : p∈c.points)
    (sorted : ((sequence s).flatMap Piece.points).Pairwise (fun a b => a.1<b.1))
    (h base : ℕ) (fresh : List Point) :
    let z := (update s base h p fresh).ret
    let new_ := made h base b c p fresh
    sequence z.tree=b.left++new_++b.right ∧ z.retired=b.prev.toList++[c]++b.next.toList ∧ z.born=new_ ∧
      z.left=b.left.getLast?.map Piece.last ∧ z.right=b.right.head?.map Piece.first ∧ z.next=base+new_.length := by
  have found := focus_hit parts present sorted
  rw [b.close.1,b.close.2] at found
  have src : sequence s=b.left++b.prev.toList++[c]++b.next.toList++b.right := by
    simpa [Border.pre,Border.post,List.append_assoc] using parts
  have written := (writeWindow_spec b.left b.right b.prev b.next c src (ends_order sorted) (made h base b c p fresh)).1
  have ⟨left,right,_⟩ := exterior b c parts sorted
  simp only [update,found];exact ⟨written,trivial,rfl,left,right,rfl⟩

theorem update_map (f : Point≃Point) {s t : Catalog.Tree} {B : Finset Point} {h base : ℕ}
    (lhs : Represents s B h) (rhs : Represents t (B.image f) h) (rel : Trees f s t)
    (p : Point) (seen : p∈UpperChain B) (fresh : List Point) :
    PatchRep f (update s base h p fresh).ret (update t base h (f p) (fresh.map f)).ret := by
  have flat : (sequence s).flatMap Piece.points=UpperChain B := lhs.1
  have sorted := flat ▸ upperChain_increasing B
  have sorted' := (show (sequence t).flatMap Piece.points=UpperChain (B.image f) from rhs.1) ▸ upperChain_increasing (B.image f)
  obtain ⟨c,hc,found⟩ := List.mem_flatMap.mp (flat ▸ seen)
  obtain ⟨pre,post,eq⟩ := List.append_of_mem hc
  obtain ⟨b,l,r⟩ := Border.around pre post
  rw [←l,←r] at eq
  have before := window eq found sorted h base fresh
  let b' := border f b
  have mapped : sequence t=b'.pre++piece f c::b'.post := by
    rw [show sequence t=_ from rel,eq,List.map_append,List.map_cons,pre_map,post_map]
  have after_ := window mapped (show f p∈(piece f c).points from List.mem_map_of_mem found) sorted' h base (fresh.map f)
  obtain ⟨tree,ret,born,lo,hi,next⟩ := before
  obtain ⟨tree',ret',born',lo',hi',next'⟩ := after_
  have mappedMade := made_map f h base b c p fresh
  change made h base b' (piece f c) (f p) (fresh.map f)=_ at mappedMade
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · unfold Trees;rw [tree',tree,mappedMade];simp [b',border]
  · rw [ret',ret];simp [b',border,Option.toList_map]
  · rw [born',born,mappedMade]
  · rw [lo',lo];simp [b',border,piece,Function.comp_def]
  · rw [hi',hi];simp [b',border,piece,Function.comp_def]
  · rw [next',next,mappedMade,List.length_map]

end DCH.Parametric.Outer.Catalog.Lifted
