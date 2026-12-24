module

public import DCH.Hull.ChartBucketSeekOrigin
import Mathlib.Tactic

/-! The first physical parent is already editable. Build the bottom
table from the actual two leaf seats, the child-list allocations, and
the enrollment receipt retained by the first publication. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys
open BucketMemory.Native.Historical (Preserves)
open NavigationChildren (Cell cells Spine)
open PairPage (Seat Named Child Built)
open HierarchySeekMachine (Held)
open scoped Classical

variable {h k g source : Rows 6} {c : Config} {x y : Child} {u r d a l b : ℕ} {ord nav : List ℕ}
    {db : DB} {book : Enrol.Book} {v : Fin 6→Word} {fb : Row} {cs : List Cell}

theorem child (add : Enrol.Added c u r g k db book v) (unused : ¬c.active u)
    {mem : Rows 6} (kept : Preserves h mem) (seat : Seat c h fb x l) {i}
    (link : Held (Arena.project h) (c.page x.1) 3 (.ptr i)) :
    let after_ := Enrol.expand c book u r (.ptr r)
    Seat after_ mem fb x l ∧ Held (Arena.project mem) (after_.page x.1) 3 (.ptr i) := by
  let post := Enrol.expand c book u r (.ptr r)
  have diff : x.1≠u := fun eq => unused (eq ▸ seat.live)
  have page : post.page x.1=c.page x.1 := Function.update_of_ne diff ..
  obtain ⟨live,⟨p,rd,tip,back⟩,use⟩ := seat.mono kept
  refine ⟨⟨(add.head_iff _).mpr (Or.inr live),?_,?_⟩,?_⟩
  · change ∃row,mem.lookup (post.page x.1)=some row ∧ row 0=.nil ∧ _
    rw [page]
    exact ⟨_,rd,tip,back.trans (congrArg Word.ptr (add.old _ live).symm)⟩
  · change LeafPage.Available c.tag fb mem x.2 (post.page x.1) l
    rw [page];exact use
  · change Held _ (post.page x.1) _ _
    rw [page];exact link.mono (NavigationSpliceRepack.projected kept)

theorem initialized (made : Initial c fb x y l b h g r d a cs ord nav)
    (add : Enrol.Added c u r g k db book v) (rd : g.lookup r=some v)
    (left : Seat c h fb x l) (right : Seat c h fb y b)
    (unused : ¬c.active u) (ne : x.1≠y.1) (q : Preserves source h) :
    let post := Enrol.expand c book u r (.ptr r)
    let root := Sentinels.Symbolic.pair u x y
    Table post k source fb root (layout x l b d a ord nav cs) ∧ Terms post k fb 1 root := by
  let post := Enrol.expand c book u r (.ptr r)
  let z := layout x l b d a ord nav cs
  let kept := z.kept r k
  have before : Preserves h kept := available made add
  obtain ⟨p,t,shape,lp,tp⟩ := made.order
  have ds : p.descriptor≠t.descriptor := distinct left right ne lp tp
  obtain ⟨first,ptr1⟩ := child add unused before left lp
  obtain ⟨last,ptr2⟩ := child add unused before right tp
  obtain ⟨res,spine,head,live⟩ := connected made add rd
  have addr : post.page u=r := Function.update_self ..
  have first_ : Located post kept fb z.slot p (PairPage.item post x) :=
    ⟨x,rfl,by simpa [z,layout] using first,ptr1⟩
  have last_ : Located post kept fb z.slot t (PairPage.item post y) :=
    ⟨y,rfl,by simpa [z,layout,ne.symm] using last,ptr2⟩
  have length : z.children.length=2 := by change cs.length=2;rw [shape];rfl
  have nodup : (z.children.map Cell.descriptor).Nodup := by
    change (cs.map Cell.descriptor).Nodup
    simp [shape,ds]
  have align : List.Forall₂ (Located post kept fb z.slot) z.children [PairPage.item post x,PairPage.item post y] := by
    rw [show z.children=[p,t] from shape];exact .cons first_ (.cons last_ .nil)
  have atRoot : post.page (Sentinels.Symbolic.pair u x y).1=r := addr
  refine ⟨⟨?_,spine,head,nodup,length,made.ordinary,made.history,?_,?_,?_,?_⟩,?_⟩
  · rw [atRoot];exact ⟨_,_,res⟩
  · rw [atRoot];exact live
  · rw [atRoot];exact fun j row hit => before _ _ (q j row hit)
  · exact .link (.tip (PairPage.item post x)) (.tip (PairPage.item post y))
  · rw [atRoot];exact align
  · have sub : Preserves kept k := z.subset r k
    exact Well.link (.tip (t:=x) ⟨l,first.mono sub⟩) (.tip (t:=y) ⟨b,last.mono sub⟩)

theorem initial {z : Parent} (history : PairPage.Origin c k source fb (.live 1 z)) :
    Editable c k source fb 0 z ∧ Terms c k fb 1 z := by
  obtain ⟨c',h,g,x,y,l,b,u,r,d,a,cs,ord,nav,v,book,db,eq,ne,unused,left,right,q,made,rd,add,rfl⟩ := history
  cases eq
  obtain ⟨table_,terms⟩ := initialized made add rd left right unused ne q
  exact ⟨⟨_,table_⟩,terms⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up
