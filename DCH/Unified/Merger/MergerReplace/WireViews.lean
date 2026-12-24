module

public import DCH.Unified.Merger.MergerReplace.Backlinks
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


namespace Wire
open SymbolicCreate MergerBands

variable {h g f : Rows 10} {i : ℕ} {v : Row}

theorem Edit.extend (a : Edit h g) (d : h.Disjoint f) : Edit (h ∪ f) (g ∪ f) := by
  refine ⟨by rw [Finmap.keys_union,Finmap.keys_union,a.keys],?_⟩
  intro j r l
  by_cases m : j ∈ h
  · rw [Finmap.lookup_union_left m] at l
    obtain ⟨u,lk,same,z⟩ := a.read _ _ l
    refine ⟨u,(Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some lk)).trans lk,same,?_⟩
    exact z.imp_right (fun ref k e => Finmap.mem_keys.mpr
      (Finmap.mem_union.mpr (.inl (Finmap.mem_keys.mp (ref k e)))))
  rw [Finmap.lookup_union_right m] at l
  exact ⟨r,under (a.sep d) l,fun _ _ => rfl,.inl rfl⟩

theorem Edit.insert (a : Edit h g) (v : Row) (i : ℕ) :
    Edit (h.insert i v) (g.insert i v) := by
  refine ⟨by rw [keys_insert_eq,keys_insert_eq,a.keys],?_⟩
  intro j r l
  by_cases e : j = i
  · subst j
    rw [Finmap.lookup_insert] at l
    obtain rfl := Option.some.inj l
    exact ⟨_,Finmap.lookup_insert _,fun _ _ => rfl,.inl rfl⟩
  rw [Finmap.lookup_insert_of_ne _ e] at l
  obtain ⟨u,lk,same,z⟩ := a.read _ _ l
  refine ⟨u,(Finmap.lookup_insert_of_ne _ e).trans lk,same,?_⟩
  exact z.imp_right (fun ref k eq => by rw [keys_insert_eq];exact Finset.mem_insert_of_mem (ref _ eq))

namespace Edit

variable (a : Edit h g)
include a

theorem low (l : h.lookup i = some v) :
    ∃ r, g.lookup i = some r ∧ r 0 = v 0 ∧ r 1 = v 1 ∧ r 2 = v 2 ∧ r 3 = v 3 ∧ r 4 = v 4 := by
  obtain ⟨r,lk,e,_⟩ := a.read _ _ l
  exact ⟨r,lk,e _ (by decide),e _ (by decide),e _ (by decide),e _ (by decide),e _ (by decide)⟩

theorem point {x} (p : TaggedPointRow h i x) : TaggedPointRow g i x := by
  obtain ⟨v,l,x,y,z⟩ := p
  obtain ⟨r,lk,b,c,d,_⟩ := a.low l
  exact ⟨r,lk,b.trans x,c.trans y,d.trans z⟩

theorem col {x} (p : SymXRow h i x) : SymXRow g i x := by
  cases x with
  | point =>
    obtain ⟨v,j,l,b,c,d⟩ := p
    obtain ⟨r,lk,u,w,_⟩ := a.low l
    exact ⟨r,j,lk,u.trans b,w.trans c,a.point d⟩
  | meet =>
    obtain ⟨v,j,k,l,m,rd,b,c,d,e,f,o,p,q,s⟩ := p
    obtain ⟨r,lk,u,w,x,y,z⟩ := a.low rd
    exact ⟨r,j,k,l,m,lk,u.trans b,w.trans c,x.trans d,y.trans e,z.trans f,
      a.point o,a.point p,a.point q,a.point s⟩

theorem entries {u w xs} (p : Gaps.Entries h u xs w) : Gaps.Entries g u xs w := by
  induction p with
  | nil => exact .nil _
  | cons lk l r x y _ ih =>
    obtain ⟨_,rd,b,c,d,_⟩ := a.low lk
    rw [← d]
    exact .cons rd (b.trans l) (c.trans r) (a.col x) (a.col y) ih

theorem records {w bs} (p : Gaps.Records h w bs) : Gaps.Records g w bs := by
  induction p with
  | nil => exact .nil
  | snoc lk l r x y it _ ih =>
    obtain ⟨_,rd,b,c,d,e,_⟩ := a.low lk
    exact .snoc rd (b.trans l) (c.trans r) (a.col x) (a.col y)
      (e.symm ▸ a.entries it) (d.symm ▸ ih)

theorem cursor {w xs} (p : Renew.Cursor h w xs) : Renew.Cursor g w xs := by
  obtain ⟨ys,path,pts,rfl⟩ := p.points
  refine ⟨ys,?_,fun x m => a.point (pts x m),rfl⟩
  clear p pts
  generalize ys.map Prod.fst = is at path ⊢
  induction is generalizing w with
  | nil => exact path
  | cons i is ih =>
    obtain ⟨e,r,l,tail⟩ := path
    obtain ⟨v,lk,_,_,_,_,z⟩ := a.low l
    exact ⟨e,v,lk,z.symm ▸ ih tail⟩

theorem cuts {xs is} (p : ShortcutCells h h xs is) : ShortcutCells g g xs is := by
  induction xs generalizing is with
  | nil => cases is <;> exact p
  | cons x xs ih =>
    cases is with
    | nil => contradiction
    | cons j js =>
      obtain ⟨⟨v,l,r,lk,b,c,d,m,n⟩,tl⟩ := p
      obtain ⟨_,rd,u,w,y,_⟩ := a.low lk
      exact ⟨⟨_,l,r,rd,u.trans b,w.trans c,y.trans d,a.point m,a.point n⟩,ih tl⟩

theorem guards {xs is} (p : GuardCells h h xs is) : GuardCells g g xs is := by
  induction xs generalizing is with
  | nil => cases is <;> exact p
  | cons x xs ih =>
    cases is with
    | nil => contradiction
    | cons j js =>
      obtain ⟨⟨v,k,l,r,lk,b,c,d,e,⟨z,i,o,read,x,y,m,n⟩,p,q⟩,tl⟩ := p
      obtain ⟨_,rd,u,w,t,s,_⟩ := a.low lk
      obtain ⟨_,rc,left,right,_⟩ := a.low read
      exact ⟨⟨_,k,l,r,rd,u.trans b,w.trans c,t.trans d,s.trans e,
        ⟨_,i,o,rc,left.trans x,right.trans y,a.point m,a.point n⟩,a.col p,a.col q⟩,ih tl⟩

theorem family {x b k l V bs} (p : Family h x b k l V bs) : Family g x b k l V bs := by
  obtain ⟨vs,rec',gs,ks,⟨u,m⟩,v,n⟩ := p
  exact ⟨a.cursor vs,a.records rec',gs,ks,⟨u,a.guards m⟩,v,a.cuts n⟩

end Edit
end Wire

end DCH.Unified.Merger.MergerReplace
