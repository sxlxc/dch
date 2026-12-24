module

public import DCH.Unified.Merger.DirectLinks.Pair
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

variable {d : Directory} {dir phi : ℕ} {I : Inputs} {loc : LocatorTable}
    {raw h g : Rows 10} {xs ys zs : List Site} {a : Site} {w : Word}

theorem Recover.low (b : Recover raw h a) (f : Fin 10) (lt : f.val < 3) :
    fieldAt h a.addr f = fieldAt raw a.addr f ∧ fieldAt h a.cache f = fieldAt raw a.cache f := by
  obtain ⟨r,v,l,m,_,x,y⟩ := b
  rw [at_read l,at_read m,at_read x,at_read y]
  fin_cases f <;> first | exact ⟨rfl,rfl⟩ | simp at lt

theorem Paint.Marks.each (m : Paint.Marks raw h w xs) (hit : a ∈ xs) :
    ∃ z, Paint.Mark raw h a z := by
  induction xs generalizing w with
  | nil => contradiction
  | cons b xs ih =>
    obtain ⟨now,tl⟩ := m
    rcases List.mem_cons.mp hit with rfl|k
    · exact ⟨_,now⟩
    exact ih tl k

theorem Paint.Painted.each (p : Paint.Painted raw h xs ys) (hit : a ∈ xs ++ ys) :
    ∃ z, Paint.Mark raw h a z :=
  (List.mem_append.mp hit).elim p.left.each p.right.each

theorem Paint.Marks.input (m : Paint.Marks raw h w xs) (path : Path raw xs)
    {side : Bool} (tags : ∀ a ∈ xs,
      SymbolicApply.TaggedPointRow raw a.cache ⟨a.point,Seed.label side⟩) : Merge.Input h xs := by
  induction xs generalizing w with
  | nil => trivial
  | cons a xs ih =>
    obtain ⟨⟨back,_,nil,_⟩,tl⟩ := m
    obtain ⟨n,rest⟩ := path
    have next := (back.low 1 (by decide)).1.trans n
    obtain ⟨u,rd,x,y,_⟩ := tags a List.mem_cons_self
    have xc := (back.low 0 (by decide)).2.trans ((at_read rd _).trans x)
    have yc := (back.low 1 (by decide)).2.trans ((at_read rd _).trans y)
    obtain ⟨r,v,l,k,c,_⟩ := back
    rw [at_read l] at next nil
    rw [at_read k] at xc yc
    exact ⟨⟨r,v,l,next,c,nil,k,xc,yc⟩,ih tl rest (fun _ q => tags _ (.tail _ q))⟩

theorem Fresh.merge (b : Fresh d dir I loc phi raw xs ys) (p : Paint.Painted raw h xs ys) :
    Merge.Ready h xs ys := by
  have sorted {us side} (l : Lane raw I side us) : Merge.Sorted us := by
    have inc := (BaseChain.of_canonical (b.rep.legal.side_canonical side)).increasing
    rw [← l.points,List.pairwise_map] at inc
    exact inc
  exact ⟨p.left.input b.left.path (fun _ m => (b.left.tagged _ m).2),
    p.right.input b.right.path (fun _ m => (b.right.tagged _ m).2),
    sorted b.left,sorted b.right,by simpa only [addresses,List.flatMap_append] using b.unique⟩

structure Writes (h g : Rows 10) (zs : List Site) : Prop where
  keys : g.keys = h.keys
  other : ∀ i, i ∉ zs.map Site.addr → g.lookup i = h.lookup i
  keep : ∀ i (f : Fin 10), f.val < 8 → f ≠ 4 → fieldAt g i f = fieldAt h i f

theorem Writes.recover (e : Writes h g zs) (o : Recover raw h a)
    (free : a.cache ∉ zs.map Site.addr) : Recover raw g a := by
  obtain ⟨r,v,l,m,c,x,y⟩ := o
  have mem : a.addr ∈ g := by
    rw [← Finmap.mem_keys,e.keys,Finmap.mem_keys];exact Finmap.mem_of_lookup_eq_some l
  obtain ⟨u,k⟩ := Finmap.mem_iff.mp mem
  have eq (f : Fin 10) (lt : f.val < 3) : u f = r f :=
    (at_read k f).symm.trans ((e.keep _ _ (by omega) (by omega)).trans (at_read l f))
  have same : resetRow u v = resetRow r v := by
    funext f
    fin_cases f <;> first | rfl | exact eq _ (by decide)
  exact ⟨u,v,k,(e.other _ free).trans m,(eq 2 (by decide)).trans c,by rw [same,x],y⟩

theorem cache_free (nd : (addresses zs).Nodup) (m : a ∈ zs) : a.cache ∉ zs.map Site.addr := by
  induction zs with
  | nil => contradiction
  | cons b zs ih =>
    change (b.addr :: b.cache :: addresses zs).Nodup at nd
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    simp only [List.map_cons,List.mem_cons,not_or]
    rcases List.mem_cons.mp m with rfl|k
    · refine ⟨Ne.symm nd.1.1,?_⟩
      intro h
      obtain ⟨x,mx,e⟩ := List.mem_map.mp h
      exact nd.2.1 (e ▸ (Merge.in_addresses x mx).1)
    exact ⟨fun e => nd.1.2 (e ▸ (Merge.in_addresses a k).2),ih nd.2.2 k⟩

theorem Fresh.trail (b : Fresh d dir I loc phi raw xs ys) (p : Paint.Painted raw h xs ys)
    (e : Writes h g (xs ++ ys)) : Hull.Trail g (I.visible.map loc.locate) := by
  suffices ∀ ps : List Point, ps ⊆ I.visible →
      Copy.Source raw (.report 5) (ps.map (Report.shell d loc)) →
      Hull.Trail g (ps.map loc.locate) from this _ (fun _ m => m) b.rep.visible
  intro ps sub src
  induction ps with
  | nil => trivial
  | cons q qs ih =>
    obtain ⟨⟨r,lk,_,n⟩,_,tl⟩ := src
    obtain ⟨a,m,_,addr⟩ := b.published q (sub List.mem_cons_self)
    obtain ⟨_,back,_⟩ := p.each m
    obtain ⟨u,v,x,y,c,z,_⟩ := e.recover back (cache_free b.unique m)
    rw [addr] at x z
    change raw.lookup (loc.locate q) = some r at lk
    obtain rfl := Option.some.inj (lk.symm.trans z)
    refine ⟨⟨u,v,a.cache,x,c,y,?_⟩,ih (fun _ k => sub (.tail _ k)) tl⟩
    cases qs <;> exact n

end DCH.Unified.Merger.DirectLinks
