module

public import DCH.Unified.Merger.DirectLinks.Transfer
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

variable {raw h g k : Rows 10} {xs ys zs : List Site} {is : List ℕ} {w : Word}
    {a : Site} {d : Directory} {dir phi : ℕ} {I : Inputs} {loc : LocatorTable}

theorem Paint.Stream.mem (s : Stream h w xs) (m : a ∈ xs) : a.node ∈ h.keys ∧ a.leaf ∈ h.keys := by
  induction xs with
  | nil => contradiction
  | cons b xs ih =>
    obtain ⟨_,_,⟨_,n,_⟩,⟨_,l,_⟩,tl⟩ := s
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨Finmap.mem_of_lookup_eq_some n,Finmap.mem_of_lookup_eq_some l⟩
    exact ih tl m

theorem Paint.Marks.prev (p : Marks raw h w xs) (m : a ∈ xs) (z : Inside h w) :
    Inside h (fieldAt h a.addr 3) := by
  induction xs generalizing w with
  | nil => contradiction
  | cons b xs ih =>
    obtain ⟨⟨⟨_,_,l,_⟩,e,_⟩,tl⟩ := p
    rcases List.mem_cons.mp m with rfl|m
    · rwa [e]
    exact ih tl m (.inr ⟨_,Finmap.mem_of_lookup_eq_some l,rfl⟩)

theorem Paint.Marks.dll (p : Marks raw h w xs) (path : Path raw xs)
    (e : Writes h k zs) : DLL k 3 1 w (xs.map Site.addr) := by
  induction xs generalizing w with
  | nil => trivial
  | cons a xs ih =>
    obtain ⟨⟨b,x,_⟩,tl⟩ := p
    obtain ⟨n,t⟩ := path
    refine ⟨(e.keep _ _ (by decide) (by decide)).trans x,?_,ih tl t⟩
    rw [e.keep _ _ (by decide) (by decide),(b.low 1 (by decide)).1,n]
    cases xs <;> rfl

theorem linked (p : Paint.Marks raw h .nil xs) (path : Path raw xs) (e : Writes h k zs)
    (u : Hull.Effect g k .nil is) (twins : ∀ a ∈ xs, TwinAt g a ys) : Linked k xs ys := by
  refine ⟨p.dll path e,?_⟩
  intro a m
  obtain ⟨_,_,_,_,n,l,z,_⟩ := p.each m
  refine ⟨?_,(e.keep _ _ (by decide) (by decide)).trans n,
    (e.keep _ _ (by decide) (by decide)).trans l,.inl ((e.keep _ _ (by decide) (by decide)).trans z)⟩
  unfold TwinAt
  rw [u.keep _ _ (by decide)]
  exact twins a m

theorem safe (p : Paint.Marks raw h .nil xs) (s : Paint.Stream raw w xs)
    (kg : k.keys = raw.keys) (e : Writes h k zs)
    (u : Hull.Effect g k .nil is) (v : Merge.Effect h g xs ys)
    (m : a ∈ xs) (other : Paint.Marks raw h .nil ys) :
    ∀ f : Fin 10, 3 ≤ f.val → Inside k (fieldAt k a.addr f) := by
  obtain ⟨_,_,_,_,n,l,z,i,j⟩ := p.each m
  have key := u.keys.trans v.keys
  have pair : Inside k (fieldAt k a.addr 8) ∧ Inside k (fieldAt k a.addr 9) := by
    by_cases hit : a.addr ∈ is
    · exact u.safe _ hit
    have eq (f : Fin 10) (ne : f ≠ 4) : fieldAt k a.addr f = fieldAt h a.addr f := by
      rw [← v.keep _ _ ne,fieldAt,fieldAt,u.other _ hit]
    rw [eq _ (by decide),eq 9 (by decide),i,j]
    exact ⟨.inl rfl,.inl rfl⟩
  intro f hf
  fin_cases f <;> try simp at hf
  · rw [e.keep _ _ (by decide) (by decide)]
    exact Hull.Inside.move (p.prev m (.inl rfl)) key
  · rw [u.keep _ _ (by decide)]
    rcases v.left a m with ⟨nil,_⟩|⟨b,mb,_,atb⟩
    · exact .inl nil
    obtain ⟨_,⟨_,_,lk,_⟩,_⟩ := other.each mb
    exact .inr ⟨_,key.symm ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk),atb⟩
  · exact .inr ⟨a.node,kg.symm ▸ (s.mem m).1,(e.keep _ _ (by decide) (by decide)).trans n⟩
  · exact .inr ⟨a.leaf,kg.symm ▸ (s.mem m).2,(e.keep _ _ (by decide) (by decide)).trans l⟩
  · exact .inl ((e.keep _ _ (by decide) (by decide)).trans z)
  · exact pair.1
  exact pair.2

theorem Fresh.finish (b : Fresh d dir I loc phi raw xs ys) (p : Paint.Painted raw h xs ys)
    (v : Merge.Effect h g xs ys) (u : Hull.Effect g k .nil (I.visible.map loc.locate)) :
    DirectLocatorInv d dir I loc phi k := by
  have e : Writes h k (xs ++ ys) := by
    refine ⟨u.keys.trans v.keys,?_,fun i f l n => (u.keep i f l).trans (v.keep i f n)⟩
    intro i m
    refine (u.other i ?_).trans (v.other i m)
    intro hit
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp hit
    obtain ⟨a,ma,_,eq⟩ := b.published q mq
    exact m (List.mem_map.mpr ⟨a,ma,eq⟩)
  have kg := e.keys.trans p.keys
  obtain ⟨_,_,_,s,t⟩ := b.streams
  have o : Overlay raw k (xs ++ ys) := by
    refine ⟨kg,b.unique,?_,?_,?_⟩
    · intro a m
      obtain ⟨_,back,_⟩ := p.each m
      exact e.recover back (cache_free b.unique m)
    · intro i m
      refine (e.other _ ?_).trans (p.other _ m)
      intro hit
      obtain ⟨a,ma,rfl⟩ := List.mem_map.mp hit
      exact m (Merge.in_addresses _ ma).1
    intro a m
    rcases List.mem_append.mp m with x|y
    · exact safe p.left s kg e u v x p.right
    have flip : Merge.Effect h g ys xs :=
      ⟨v.keys,fun i m => v.other _ (by simpa [Merge.support,or_comm] using m),v.keep,v.right,v.left⟩
    exact safe p.right t kg e u flip y p.left
  refine ⟨raw,xs,ys,b.rep,o,?_,b.left,b.right,linked p.left b.left.path e u v.left,
    linked p.right b.right.path e u v.right,b.published,u.path,b.bases,b.away⟩
  obtain ⟨i,r,⟨x,y,_,_,_,l,x1,m,x2,n,x3⟩,rd,left,right,_⟩ := b.root
  obtain ⟨_,a1,b1⟩ := o.low l
  obtain ⟨_,a2,b2⟩ := o.low m
  obtain ⟨_,a3,b3⟩ := o.low n
  obtain ⟨_,a4,b4⟩ := o.low rd
  exact ⟨i,_,⟨x,y,_,_,_,a1,(b1 0 (by decide)).trans x1,a2,(b2 0 (by decide)).trans x2,
    a3,(b3 0 (by decide)).trans x3⟩,a4,(b4 0 (by decide)).trans left,(b4 1 (by decide)).trans right⟩

end DCH.Unified.Merger.DirectLinks
