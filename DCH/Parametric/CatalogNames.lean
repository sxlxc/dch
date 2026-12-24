module

public import DCH.Parametric.CatalogTrace

/-! All chunk names allocated by a rank cascade form one contiguous fresh
interval, including chunks created and retired by the same public call. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic Tournament ChainTree IntervalTree Cslib.Algorithms.Lean
open scoped Classical

def Promotion.names (p : Promotion) := p.issued.born.map Piece.name

def Added.names {σ rep d} (z : Added (σ := σ) rep d) := z.singleton.born.map Piece.name ++ z.joins.flatMap Promotion.names

def Removed.names {σ rep d} (z : Removed (σ := σ) rep d) := z.patch.toList.flatMap (fun a => a.born.map Piece.name)

theorem build_names (h base : ℕ) (pos : 0<h) (xs : List Point) :
    let z := (build base h xs).ret
    z.born.map Piece.name=List.range' base z.born.length ∧ z.next=base+z.born.length := by
  have packed := (packList_spec h pos xs).2
  obtain ⟨items,names⟩ := pieces_spec base (packList h xs) (fun c hc => List.ne_nil_of_length_pos (packed c hc).1)
  have len := congrArg List.length items
  simpa only [build,List.length_map] using And.intro (names.trans (congrArg (List.range' base) (by simpa using len.symm))) (rfl : base+(pieces base (packList h xs)).length=base+(pieces base (packList h xs)).length)

theorem publish_names {σ rep dep} (h : ℕ) (pos : 0<h) (c : Cache Tree dep) (base : ℕ) (seed : Tree)
    (bs : Buckets (Route dep)) (js : List (Birth (σ := σ) rep)) :
    let out := publish h c base seed bs js
    out.changes.flatMap Promotion.names=List.range' base (issued out.changes) ∧ out.next=base+issued out.changes := by
  induction bs generalizing base seed js with
  | nil => simp [publish,issued]
  | cons q qs ih =>
    cases js with
    | nil => simp [publish,issued]
    | cons b rest =>
      let one := (build base h b.chain).ret
      let tail := publish h c one.next one.tree qs rest
      obtain ⟨items,next⟩ := build_names h base pos b.chain
      obtain ⟨old,final⟩ := ih one.next one.tree rest
      change one.born.map Piece.name++tail.changes.flatMap Promotion.names=List.range' base (one.born.length+issued tail.changes) ∧
        tail.next=base+(one.born.length+issued tail.changes)
      change one.next=base+one.born.length at next
      change tail.changes.flatMap Promotion.names=List.range' one.next (issued tail.changes) at old
      change tail.next=one.next+issued tail.changes at final
      exact ⟨by rw [show one.born.map Piece.name=_ from items,old,next,List.range'_append_1],by omega⟩

theorem added_names {σ ops rep φ C d} (hs : Merger.Spec (σ := σ) ops rep φ C) (s : Store rep d) (g h : ℕ)
    (pos : 0<h) (p : Point) (v : Added rep d) (done : (s.add hs g h p).ret=some v) :
    v.names=List.range' s.fresh v.issues ∧ v.store.fresh=s.fresh+v.issues := by
  obtain ⟨_,_,one,joined,next⟩ := add_origin hs s g h p v done
  let leaf := (build s.fresh h [p]).ret
  let pub := publish h s.chunks leaf.next leaf.tree s.head.ranks v.primary.births
  obtain ⟨first,adv⟩ := build_names h s.fresh pos [p]
  obtain ⟨rest,last⟩ := publish_names h pos s.chunks leaf.next leaf.tree s.head.ranks v.primary.births
  simp only [Added.names,Added.issues,one,joined,next]
  change leaf.born.map Piece.name++pub.changes.flatMap Promotion.names=List.range' s.fresh (leaf.born.length+issued pub.changes) ∧
    pub.next=s.fresh+(leaf.born.length+issued pub.changes)
  change leaf.next=s.fresh+leaf.born.length at adv
  change pub.next=leaf.next+issued pub.changes at last
  change leaf.born.map Piece.name=List.range' s.fresh leaf.born.length at first
  change pub.changes.flatMap Promotion.names=List.range' leaf.next (issued pub.changes) at rest
  exact ⟨by rw [first,rest,adv,List.range'_append_1],by omega⟩

theorem patch_names (tree : Tree) (h base : ℕ) (pos : 0<h) (p : Point) (fresh : List Point) :
    let z := (update tree base h p fresh).ret
    z.born.map Piece.name = List.range' base z.born.length ∧ z.next=base+z.born.length := by
  cases pick : (focusCall (key p) tree).ret with
  | none => simp [update,pick]
  | some a => simpa only [update,pick,build] using build_names h base pos (fragment a p fresh)

theorem removed_names {σ ops rep φ C d} (hs : Merger.Spec (σ := σ) ops rep φ C) (s : Store rep d) (h : ℕ)
    (pos : 0<h) (own : s.head.Owned) (i : Address) (v : Removed rep d) (done : (s.remove hs h own i).ret=some v) :
    v.names=List.range' s.fresh v.issues ∧ v.store.fresh=s.fresh+v.issues := by
  obtain ⟨_,_,patch,next⟩ := remove_origin hs s h own i v done
  cases e : v.primary.hit
  · simp [Removed.names,Removed.issues,patch,next,e]
  · simpa [Removed.names,Removed.issues,patch,next,e] using patch_names (s.chunks.get v.primary.slot) h s.fresh pos v.primary.point v.primary.exposed

end DCH.Parametric.Outer.Catalog
