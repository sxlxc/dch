module
public import DCH.Unified.Merger.TwoPhaseEngine.StampInitial
import Mathlib.Tactic

/-! The initializer and the front pass may choose different witnesses for
the live graph. The physical site chain determines every splitter handle.
A joined splitter admitting the full coloring has two empty outer blocks,
which the header records with two null fingers. A fresh single tree
instead records the two sentinels in its guard fields. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Stamp
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront
open DisjointCoreWindow SpineCore PerturbCmp Filter
open TieBookWrapper (Heap Row Name)
open SplitterFast (fastSplitter)
open scoped Classical

section
variable {x y : Data} {r : ℕ} {h g k : Heap} {sd : Bool} {z : SiteData}
  {I : Inputs} {K : Finset Point}

structure Physical (x : Data) (r : ℕ) (h : Heap) : Prop where
  physical : ∃ base g tab, LiveGraph x r base g tab ∧ SpineOverlay x g h
  header : h.lookup r = some (headerRow x)

private theorem agree {xs ys : List SiteData} {px py : List SpineCore.Patch}
    (one : SpineCore.Mask g h px) (two : SpineCore.Mask k h py)
    (left : SpineCore.Path g .site (xs.map siteEntry))
    (right : SpineCore.Path k .site (ys.map siteEntry))
    (start : front (xs.map SiteData.addr) = front (ys.map SiteData.addr)) :
    xs.map SiteData.addr = ys.map SiteData.addr := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | contradiction
  | cons z xs ih =>
    cases ys with
    | nil => contradiction
    | cons w ys =>
      have addr := Word.ptr.inj (show Word.ptr z.addr = .ptr w.addr from start)
      obtain ⟨⟨⟨_,lk,tail,_⟩,_⟩,more⟩ := left
      obtain ⟨⟨⟨_,rk,rest,_⟩,_⟩,next⟩ := right
      obtain ⟨q,read,fields⟩ := one.read lk
      obtain ⟨t,read',other⟩ := two.read rk
      change h.lookup z.addr = some q at read
      rw [addr] at read
      obtain rfl := Option.some.inj (read.symm.trans read')
      refine congrArg₂ List.cons addr (ih more next ?_)
      have eq := tail.symm.trans ((fields 1 (by decide)).symm.trans
        ((other 1 (by decide)).trans rest))
      simpa only [SpineCore.head,List.map_map,Function.comp_def,siteEntry] using eq

theorem Physical.addresses (a : Physical x r h) (b : Physical y r h) (sd : Bool) :
    (x.archive sd).map SiteData.addr = (y.archive sd).map SiteData.addr := by
  obtain ⟨_,_,_,live,ov⟩ := a.physical
  obtain ⟨_,_,_,alt,ov'⟩ := b.physical
  apply agree ov.toMask ov'.toMask (paths live sd .site) (paths alt sd .site)
  have eq := Option.some.inj (a.header.symm.trans b.header)
  cases sd
  · exact congrFun eq 4
  exact congrFun eq 5

theorem Physical.handle (a : Physical x r h) (mz : z ∈ x.archive sd) :
    ∃ row, h.lookup z.addr = some row ∧ row 4 = z.handle := by
  obtain ⟨_,_,_,live,ov⟩ := a.physical
  obtain ⟨p,q,rd⟩ := (Scrubbing.site_old live.graph (both_mem mz)).1
  have mem : z.addr ∈ x.both.flatMap SiteData.ids :=
    List.mem_flatMap.mpr ⟨z,both_mem mz,by simp [SiteData.ids]⟩
  obtain ⟨_,lk,fields⟩ := ov.read (Placement.internal live.graph live.placed (.inr mem) rd)
  exact ⟨_,lk,fields 4 (by decide)⟩

theorem Physical.handles (a : Physical x r h) (b : Physical y r h) (mz : z ∈ y.archive sd) :
    ∃ w ∈ x.archive sd, w.handle = z.handle := by
  have m := List.mem_map_of_mem (f:=SiteData.addr) mz
  rw [←a.addresses b] at m
  obtain ⟨w,mw,addr⟩ := List.mem_map.mp m
  obtain ⟨_,lk,v⟩ := a.handle mw
  obtain ⟨_,rd,u⟩ := b.handle mz
  rw [addr] at lk
  exact ⟨w,mw,v.symm.trans ((congrFun (Option.some.inj (lk.symm.trans rd)) 4).trans u)⟩

open SplitterFast in
theorem Physical.treeHeader {j : Bool} {v d} (a : Physical x r h) (mz : z ∈ x.archive sd)
    (header : Header j z.handle v d z.storage) :
    ∃ i row, z.handle = .ptr i ∧ h.lookup i = some row ∧
      row 9 = .scalar (Splitter.Full.number j) ∧ row 1 = v 24 ∧ row 5 = v 8 := by
  obtain ⟨_,_,_,live,ov⟩ := a.physical
  obtain ⟨i,addr,_,storage⟩ := header
  have read : z.storage.lookup i = some (snap v j) := by rw [storage,Finmap.lookup_insert]
  have loan := ((live.graph.resident sd).trees z mz).2.2.2.1 _ _ read
  have mem : i ∈ x.both.flatMap SiteData.ids :=
    List.mem_flatMap.mpr ⟨z,both_mem mz,List.mem_append_right _ (Finset.mem_toList.mpr
      (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some read)))⟩
  obtain ⟨_,lk,fields⟩ := ov.rows _ _ (Placement.internal live.graph live.placed (.inr mem) loan)
  exact ⟨i,_,addr,lk,(fields 9).resolve_right (fun hit => Word.noConfusion
    (show Word.scalar (Splitter.Full.number j) = .nil from hit.2.1)),
    (fields 1).resolve_right (by simp),(fields 5).resolve_right (by simp)⟩

private theorem stores_off {i : ℕ} {ys : List SiteData} (nd : (ys.flatMap SiteData.ids).Nodup)
    (m : z ∈ ys) (inKeys : i ∈ z.storage.keys.toList)
    (y : SiteData) (my : y ∈ ys) :
    (Phase.site.patch (siteEntry y)).addr ≠ i := by
  let js (w : SiteData) := [w.addr,w.lo.addr,w.hi.addr] ++ (w.lo.line.map Line.addr).toList ++
    (w.hi.line.map Line.addr).toList ++ (w.owner.map OwnerRec.addr).toList
  have row : (Phase.site.patch (siteEntry y)).addr ∈ js y := by
    cases e : y.owner <;> simp [siteEntry,Phase.patch,js,e]
  have mem : i ∈ z.ids := List.mem_append_right _ inKeys
  have cell : (Phase.site.patch (siteEntry y)).addr ∈ y.ids := List.mem_append_left _ row
  induction ys with
  | nil => contradiction
  | cons w ys ih =>
    obtain ⟨n,s,d⟩ := List.nodup_append.mp (show (w.ids ++ ys.flatMap SiteData.ids).Nodup from nd)
    rcases List.mem_cons.mp m with rfl|rest
    · rcases List.mem_cons.mp my with rfl|my
      · exact (List.nodup_append.mp n).2.2 _ row _ inKeys
      exact fun e => d _ mem _ (List.mem_flatMap.mpr ⟨_,my,cell⟩) e.symm
    rcases List.mem_cons.mp my with rfl|my
    · exact d _ cell _ (List.mem_flatMap.mpr ⟨_,rest,mem⟩)
    exact ih s rest my

private theorem no_patch {i : ℕ} {j : Fin 10} (nd : (x.both.flatMap SiteData.ids).Nodup)
    (mz : z ∈ x.archive sd) (mem : i ∈ z.storage.keys.toList) (port : j.val < 8)
    {p : Patch} (m : p ∈ schedule x) (addr : p.addr = i) (at_ : j = p.a ∨ j = p.b) :
    False := by
  have lane (b) (hit : p ∈ (jobs x b .lane).map Phase.lane.patch) : False := by
    obtain ⟨⟨_,_⟩,_,rfl⟩ := List.mem_map.mp hit
    simp [Phase.patch] at at_
    omega
  have site (b) (hit : p ∈ (jobs x b .site).map Phase.site.patch) : False := by
    obtain ⟨_,e,rfl⟩ := List.mem_map.mp hit
    obtain ⟨_,elem,rfl⟩ := List.mem_map.mp e
    exact stores_off nd (both_mem mz) mem _ (both_mem elem) addr
  have cut (b) (hit : p ∈ (jobs x b .cut).map Phase.cut.patch) : False := by
    obtain ⟨⟨_,_⟩,_,rfl⟩ := List.mem_map.mp hit
    simp [Phase.patch] at at_
    omega
  simp only [schedule,List.mem_append,List.not_mem_nil,or_false] at m
  rcases m with m|m|m|m|m|m
  · exact lane _ m
  · exact lane _ m
  · exact site _ m
  · exact site _ m
  · exact cut _ m
  exact cut _ m

open SplitterFast in
theorem Physical.singleHeader {v d} (a : Physical x r h) (mz : z ∈ x.archive sd)
    (header : Header false z.handle v d z.storage) :
    ∃ i row, z.handle = .ptr i ∧ h.lookup i = some row ∧ row 6 = v 9 ∧ row 7 = v 10 := by
  obtain ⟨_,_,_,live,ov⟩ := a.physical
  obtain ⟨i,addr,_,storage⟩ := header
  have read : z.storage.lookup i = some (snap v false) := by rw [storage,Finmap.lookup_insert]
  have loan := ((live.graph.resident sd).trees z mz).2.2.2.1 _ _ read
  have mem := Finset.mem_toList.mpr (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some read))
  have hit : i ∈ x.both.flatMap SiteData.ids :=
    List.mem_flatMap.mpr ⟨z,both_mem mz,List.mem_append_right _ mem⟩
  obtain ⟨row,lk,fields⟩ := ov.rows _ _ (Placement.internal live.graph live.placed (.inr hit) loan)
  have nd := live.graph.unique
  simp only [Data.ids,List.nodup_cons,List.nodup_append] at nd
  have ok (j : Fin 10) (port : j.val < 8) : row j = snap v false j := by
    apply (fields j).resolve_right
    rintro ⟨_,_,_,p,m,addr,at_⟩
    exact no_patch nd.2.2.1 mz mem port m addr at_
  exact ⟨_,_,addr,lk,ok 6 (by decide),ok 7 (by decide)⟩

/-- Both extreme blocks are empty whenever the header is tagged as joined. -/
def EmptyBlocks (h : Heap) (w : Word) :=
  ∀ i row, w = Word.ptr i → h.lookup i = some row →
    row 9 = .scalar (Splitter.Full.number true) → row 1 = .nil ∧ row 5 = .nil

theorem FreshArchive.empty (fresh : FreshArchive x) (a : Physical x r h) (mz : z ∈ x.archive sd) :
    EmptyBlocks h z.handle := by
  intro i row addr lk tag
  have tree := (fresh _ (both_mem mz)).2
  change SplitterFast.closed _ _ _ _ _ at tree
  rcases tree with ⟨nil,_⟩|⟨_,j,v,d,header,rep⟩
  · rw [nil] at addr; contradiction
  obtain ⟨u,t,ptr,eq,flag,left,right⟩ := a.treeHeader mz header
  obtain rfl := Word.ptr.inj (ptr.symm.trans addr)
  obtain rfl := Option.some.inj (eq.symm.trans lk)
  cases j
  · have bad := Word.scalar.inj (flag.symm.trans tag)
    norm_num [Splitter.Full.number] at bad
  obtain ⟨xs,ys,zs,p,q,f,g,layout,eq,_,valid,_⟩ :=
    (show SplitterFast.JoinedRep _ _ _ _ _ from rep)
  have lo : xs.length ≤ 0 := valid.bracket.lower
  have hi : z.entries.length ≤ xs.length + ys.length := valid.bracket.upper
  have len := congrArg List.length eq
  simp only [Splitter.values,List.length_map,List.length_append] at len
  have l : xs = [] := List.length_eq_zero_iff.mp (by omega)
  have u : zs = [] := List.length_eq_zero_iff.mp (by omega)
  rw [left,right,layout.left,layout.side.left,l,u]
  exact ⟨rfl,rfl⟩

def Sentinels (h : Heap) (w : Word) :=
  ∀ i row, w = Word.ptr i → h.lookup i = some row →
    row 9 = .scalar (Splitter.Full.number false) → row 6 = .nil ∧ row 7 = .nil

open Splitter.ClosedTree in
theorem FreshArchive.sentinels (fresh : FreshArchive x) (a : Physical x r h) (mz : z ∈ x.archive sd) :
    Sentinels h z.handle := by
  intro i row addr lk tag
  have tree := (fresh _ (both_mem mz)).2
  change SplitterFast.closed _ _ _ _ _ at tree
  rcases tree with ⟨nil,_⟩|⟨_,j,v,d,header,rep⟩
  · rw [nil] at addr;contradiction
  cases j
  · obtain ⟨u,t,ptr,eq,left,right⟩ := a.singleHeader mz header
    obtain rfl := Word.ptr.inj (ptr.symm.trans addr)
    obtain rfl := Option.some.inj (eq.symm.trans lk)
    obtain ⟨xs,_,_,eq,_,_,_,⟨l,r,active⟩,_⟩ :=
      (show SplitterFast.Single _ _ _ _ _ from rep)
    have lo : l ≤ 0 := active.guard.red
    have hi : z.entries.length < r := active.guard.blue
    have cap := active.guard.bound
    have len := size_eq eq
    rw [left,right,active.left,active.right,show l = 0 by omega,show r = xs.length+1 by omega,
      ptr_zero,ptr_past]
    exact ⟨rfl,rfl⟩
  obtain ⟨u,t,ptr,eq,flag,_,_⟩ := a.treeHeader mz header
  obtain rfl := Word.ptr.inj (ptr.symm.trans addr)
  obtain rfl := Option.some.inj (eq.symm.trans lk)
  have bad := Word.scalar.inj (flag.symm.trans tag)
  norm_num [Splitter.Full.number] at bad

open Splitter.ClosedTree in
theorem EmptyBlocks.guards {τ : Params} {S T : Finset Point} {H : Finset Shortcut}
    (empty : EmptyBlocks h z.handle) (sent : Sentinels h z.handle)
    (a : Physical x r h) (mz : z ∈ x.archive sd) :
    Guards τ S T H z := by
  intro joined
  obtain ⟨_,_,_,live,_⟩ := a.physical
  obtain ⟨_,len,⟨c,tree⟩,_⟩ := (live.graph.resident sd).trees z mz
  obtain ⟨j,old,v,d,header,rep⟩ := id joined
  obtain ⟨i,row,ptr,eq,flag,left,right⟩ := a.treeHeader mz header
  have ne : z.entries ≠ [] := by
    change SplitterFast.closed _ _ _ _ _ at tree
    rcases tree with ⟨nil,_⟩|⟨ne,_⟩
    · rw [nil] at ptr;contradiction
    exact ne
  cases j
  · obtain ⟨u,t,addr,lk,west,east⟩ := a.singleHeader mz header
    obtain ⟨lo,hi⟩ := sent i row ptr eq flag
    obtain rfl := Word.ptr.inj (addr.symm.trans ptr)
    obtain rfl := Option.some.inj (lk.symm.trans eq)
    obtain ⟨xs,p,m,vals,shape,ld,rd,⟨l,r,active⟩,phi⟩ :=
      (show SplitterFast.Single _ _ _ _ _ from rep)
    have bound := active.guard.bound
    have ord := active.guard.ordered
    have nx := size_eq vals
    rw [west,active.left] at lo
    rw [east,active.right] at hi
    have lzero : l = 0 := by
      by_contra! bad
      rw [ptr_item (by omega) (by omega)] at lo
      contradiction
    have rlast : r = xs.length + 1 := by
      by_contra! bad
      rw [ptr_item (by omega) (by omega)] at hi
      contradiction
    apply Guards.fresh _ len joined
    exact .inr ⟨ne,false,v,d,header,xs,p,m,vals,shape,ld,rd,⟨l,r,active.loc,active.left,active.right,
      ord,bound,by rw [lzero];omega,show z.entries.length < r by omega⟩,phi⟩
  obtain ⟨xs,ys,zs,p,q,f,g,layout,keys,ord,_,fee⟩ :=
    (show SplitterFast.JoinedRep _ _ _ _ _ from rep)
  obtain ⟨lo,hi⟩ := empty i row ptr eq flag
  rw [left,layout.left] at lo
  rw [right,layout.side.left] at hi
  have nil {us : List FingerTree24Mut.Item} (hp : Splitter.firstPtr us = .nil) :
      us = [] := by cases us <;> first | rfl | contradiction
  have full : fastSplitter.closed z.handle z.entries (CertRefine.SplitterIO.allBoth _)
      z.splitterPhi z.storage := by
    refine .inr ⟨ne,true,v,d,header,xs,ys,zs,p,q,f,g,layout,keys,ord,⟨⟨?_,?_,?_,?_⟩⟩,fee⟩
    all_goals
      have n := congrArg List.length keys
      simp only [Splitter.values,List.length_map,List.length_append,nil hi,nil lo,List.length_nil] at n
      simp only [CertRefine.SplitterIO.allBoth,nil lo,List.length_nil]
      omega
  exact Guards.fresh full len joined

/-- Any physical interpretation of the initialized spine may be used by
the first edit. It need not agree on hidden implementation details. -/
theorem FreshArchive.transport (fresh : FreshArchive x) (a : Physical x r h) (b : Physical y r h) :
    GuardedArchive y I K := by
  apply Filter.Eventually.of_forall
  intro τ sd z mz _ T H
  obtain ⟨w,mw,handle⟩ := a.handles b mz
  have empty := fresh.empty a mw
  rw [handle] at empty
  have sent := fresh.sentinels a mw
  rw [handle] at sent
  exact empty.guards sent b mz

end

variable {r : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f owned ext : Heap}
  {s t : SpineFront.FrontMem} {a : Anchors} {x y data : Data} {lo hi : Loc}
  {rows : List (Bool × SiteData)} {l right : List ℕ} {vs : List Loc}

/-- This directly supplies the input of `GuardedArchive.opening` for the
first call, even when the front pass picks a different live graph. -/
theorem FreshArchive.front (fresh : FreshArchive x) (first : SpineFront.Layout x r I u h)
    (post : SpineFront.PostFront r I J K G u u' b flip p xs h f s t owned ext y data
      a lo hi rows l right vs) :
    GuardedArchive (frontSource post).x I K := by
  obtain ⟨_,_,sl⟩ := post.slab
  exact fresh.transport ⟨first.physical,first.header⟩ ⟨sl.full (.of_physical first.physical first.header),sl.header⟩

end DCH.Unified.Merger.TwoPhaseEngine.Stamp
