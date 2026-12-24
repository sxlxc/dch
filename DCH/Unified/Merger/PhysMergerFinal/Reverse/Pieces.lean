module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Layers
public import DCH.Unified.Merger.DisjointCoreTwoPhase.FragmentBatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion CertRefine Decode
open SplitterFast (fastSplitter)

open TieBookWrapper (Split)
open DCH.Unified.JoinDelete Cleanup
variable {h f g b b' : Heap} {x : Data} {sd : Bool} {es : List Entry} {e : Entry}
  {is js : List ℕ} {d : BoundRec} {i : ℕ} {row : TieBookWrapper.Row}

variable {z : SiteData} {j : BandJob} {cut hi : BoundRec} {zs : List SiteData}

theorem Sheet.strip (s : Sheet x sd b h es)
    (reg : Region b f (boundaryIds d ++ is)) (rd : EndRows b d) :
    ∃ g b', Cleanup.isolated d .nil ∧ Split h (descriptor d .nil) g ∧
      Sheet x sd b' g es ∧ Region b' f is ∧
      (∀ i ∈ is, b'.lookup i = b.lookup i) := by
  obtain ⟨m,own,first,rest⟩ := layer_bound reg rd
  obtain ⟨top,sep,_⟩ := s.rows.split
  rw [first.eq] at sep
  obtain ⟨part,_⟩ := sep.swap first.sep
  have base := Region.of_split (xs:=boundaryIds d) first
    (by ext i;rw [Finmap.mem_keys,List.mem_toFinset,owned_bound]) (List.nodup_append.mp reg.unique).1
  exact ⟨_,m,own,part,s.drop base part (owned_bound _),rest,
    fun _ mi => Refine.projected base _ ((rest.domain _).mpr (.inl mi))⟩

theorem Sheet.cuts (s : Sheet x sd f h (.cuts z :: es)) :
    ∃ g d, Split h d g ∧ Cuts d z .nil (cur es) ∧ Sheet x sd f g es := by
  have empty : Empty h z := s.live _ List.mem_cons_self
  have nd := (List.nodup_append.mp s.rows.unique).1
  obtain ⟨cuts,g,part⟩ := cutHeap_split empty.owner empty.storage nd s.links.1
    empty.low.1 empty.high.1 (fun l m => m.elim (empty.low.2 l) (empty.high.2 l))
  refine ⟨g,_,part,cuts,s.detach (Region.of_split part ?_ nd)⟩
  ext i
  rw [Finmap.mem_keys,List.mem_toFinset,cutHeap,Finmap.mem_union,Finmap.mem_union,
    owned_bound,owned_bound]
  simp [Entry.ids,SiteData.ids,empty.owner,empty.storage,boundaryIds,DisjointCore.single,Finmap.notMem_empty]
  simp only [or_assoc,or_left_comm,or_comm]

theorem Sheet.orphan (s : Sheet x sd f h (.left j cut :: es)) :
    ∃ g, Split h (orphanHeap j cut (cur es)) g ∧ Orphan j cut (cur es) ∧ Sheet x sd f g es := by
  obtain ⟨k,b,rfl,off,tail,reg,body⟩ := s.peel
  change Region b f (boundaryIds j.lo ++ boundaryIds cut) at reg
  have lo : EndRows b j.lo := ⟨body.1.2.1,fun l m => (body.1.2.2 l m).1⟩
  obtain ⟨v,o,own,one,tail,rest,eq⟩ := tail.strip reg lo
  obtain ⟨g,u,second,two,tail,nothing,_⟩ := tail.strip
    (is:=[]) (d:=cut) (by rwa [List.append_nil]) (ends_move body.2 eq)
  have same : u = f := nothing.unique_base (identical _ ) |>.symm
  subst u
  rw [two.eq] at one
  obtain ⟨sep,sep'⟩ := rows_disjoint_union_right.mp one.sep
  have both : Split k (descriptor j.lo .nil ∪ descriptor cut .nil) g :=
    ⟨one.eq.trans Finmap.union_assoc.symm,rows_disjoint_union_left.mpr ⟨sep',two.sep⟩⟩
  obtain ⟨free,part⟩ := Crossing.appendRow both off (j.leftHalf cut (cur es))
  exact ⟨g,part,⟨own,second,sep,free⟩,tail⟩

theorem Sheet.prefixCuts (s : Sheet x sd f h (cutEntries zs ++ es)) :
    ∃ g, Sheet x sd f g es ∧
      ∀ {d k w job}, PendingRows d g (cur es) 0 k w job →
        PendingRows d h (cur (cutEntries zs ++ es)) zs.length k w job := by
  induction zs generalizing h with
  | nil => exact ⟨h,s,fun p => p⟩
  | cons z zs ih =>
    obtain ⟨k,_,part,cuts,more⟩ := Sheet.cuts (z:=z) (es:=cutEntries zs ++ es) s
    obtain ⟨g,tail,run⟩ := ih more
    exact ⟨g,tail,fun p => .cuts part cuts (run p)⟩

theorem Sheet.right (s : Sheet x sd f h (.right i cut hi :: cutEntries zs ++ es)) :
    ∃ g b, Sheet x sd b g es ∧ Region b f (boundaryIds hi) ∧ Anchor x sd b true hi ∧
      ∀ {k w job}, PendingRows hi g (cur es) 0 k w job →
        Streak h (.ptr i) zs.length k w job := by
  obtain ⟨u,m,rfl,fresh,tail,body,cell⟩ := s.peel
  change Region m f (boundaryIds cut ++ boundaryIds hi) at body
  obtain ⟨k,b,own,part,more,reg,eq⟩ := tail.strip body cell.1
  obtain ⟨g,sheet,go⟩ := more.prefixCuts
  exact ⟨g,b,sheet,reg,cell.2.move eq,fun p => .mk fresh own part (go p)⟩

theorem Sheet.flush (s : Sheet x sd f h (.right i cut hi :: cutEntries zs)) :
    Streak h (.ptr i) zs.length f .nil none := by
  rw [←List.append_nil (cutEntries zs)] at s
  obtain ⟨g,b,tail,reg,live,step⟩ := s.right
  have same : g = b := (identical g).unique_base tail.rows
  subst g
  obtain ⟨k,own,part,nothing⟩ := layer_bound (d:=hi) (is:=[]) (f:=f)
    (by rwa [List.append_nil]) ⟨live.2.1,fun l m => (live.2.2 l m).1⟩
  have eq : k = f := (identical k).unique_base nothing
  subst k
  exact step (.stop (.inl rfl) own part)

def combineJob (j : BandJob) (hi : BoundRec) : BandJob :=
  {j with hi, startR := .ptr hi.vertex.addr}

theorem Sheet.pair {d : BoundRec} (s : Sheet x sd f h
    (.right i cut hi :: (cutEntries zs ++ .left j d :: es))) :
    ∃ g b, Streak h (.ptr i) zs.length g (cur es) (some (combineJob j hi)) ∧
      Sheet x sd b g es ∧ Region b f (boundaryIds j.lo ++ boundaryIds hi) ∧
      Anchor x sd b false j.lo ∧ Anchor x sd b true hi := by
  obtain ⟨k,o,tail,high,live,step⟩ := s.right
  obtain ⟨m,c,rfl,off,more,reg,cell⟩ := tail.peel
  change Region c o (boundaryIds j.lo ++ boundaryIds d) at reg
  obtain ⟨g,b,own,part,sheet,low,eq⟩ := more.strip reg.move cell.2
  have a := cell.1.move eq
  have high' := live.move (g:=b) (fun _ mi =>
    (Refine.projected low _ ((high.domain _).mpr (.inl mi))).symm)
  refine ⟨g,b,step ?_,sheet,low.compose high,a,high'⟩
  exact .pair (j:=combineJob j hi) rfl (part.fresh off).2 (sheet.rows.keep _ _ a.2.1)
    (sheet.rows.keep _ _ high'.2.1) own
    (swapSplit ((swapSplit part).insert (part.fresh off).1 (j.leftHalf d (cur es))))

end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse
