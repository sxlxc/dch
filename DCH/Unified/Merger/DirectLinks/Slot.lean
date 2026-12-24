module

public import DCH.Unified.Merger.DirectLinks.View
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

open Splice MergerReplaceCycle.Shared

def prev (root i : ℕ) : Word := if i = root then .nil else .ptr i
def slot (side : Bool) (root i : ℕ) : Fin 10 := if i = root then Seed.field side else 1

structure Slot (h : Rows 10) (root : ℕ) (side : Bool) (xs : List Site)
    (a : Site) (c : Cut) : Prop where
  stored : c.Stored h
  addr : c.victim = a.addr
  cache : c.cache = a.cache
  prior : c.old 3 = prev root c.parent
  field : c.field = slot side root c.parent
  parent : c.parent = root ∨ c.parent ∈ addresses xs

variable {d : Directory} {dir : ℕ} {I : Inputs} {loc : LocatorTable} {side : Bool}
  {h g : Rows 10} {root : ℕ} {xs ys : List Site} {a : Site}

theorem front_eq (xs : List Site) : Search.front (xs.map Site.addr) = front xs := by
  cases xs <;> rfl

theorem View.incoming (v : View d dir I loc side h root xs ys) (hit : a ∈ xs)
    (keep : ∀ i, i = root ∨ i ∈ addresses (xs ++ ys) → g.lookup i = h.lookup i) :
    ∃ c, Slot g root side xs a c := by
  have free := v.free
  have nd := v.nd
  simp only [addresses,List.flatMap_append,List.mem_append,not_or,List.nodup_append] at free nd
  have rootFree : root ∉ addresses xs := free.1
  have mem (b) (m : b ∈ xs) := Merge.in_addresses b m
  have sub (i) (m : i ∈ addresses xs) : g.lookup i = h.lookup i :=
    keep _ (.inr (by rw [addresses,List.flatMap_append];exact List.mem_append_left _ m))
  obtain ⟨r,rd,first,_⟩ := v.rootRow
  suffices ∀ zs : List Site, zs ⊆ xs → (addresses zs).Nodup → a ∈ zs →
      ∀ j u, g.lookup j = some u → u (slot side root j) = front zs →
        (j = root ∨ j ∈ addresses xs) → j ∉ addresses zs →
        DLL h 3 1 (prev root j) (zs.map Site.addr) → ∃ c, Slot g root side xs a c by
    exact this xs (fun _ m => m) nd.1 hit root r ((keep _ (.inl rfl)).trans rd)
      (by simpa [slot] using first) (.inl rfl) rootFree (by simpa [prev] using v.x.1)
  intro zs
  induction zs with
  | nil => simp
  | cons b zs ih =>
    intro incl uniq k j u lk edge inside apart dll
    obtain ⟨pr,nx,tl⟩ := dll
    have mb := incl List.mem_cons_self
    obtain ⟨ma,mc⟩ := mem b mb
    obtain ⟨t,z,lt,_,c,lz,_⟩ := v.rows b (List.mem_append_left _ mb)
    have live := (sub _ ma).trans lt
    change (b.addr :: b.cache :: addresses zs).Nodup at uniq
    change j ∉ b.addr :: b.cache :: addresses zs at apart
    simp only [List.nodup_cons,List.mem_cons,not_or] at uniq apart
    have notRoot : b.addr ≠ root := fun e => rootFree (e ▸ ma)
    rw [at_read lt] at pr nx
    rcases List.mem_cons.mp k with e|k
    · subst a
      exact ⟨⟨j,slot side root j,b.addr,b.cache,u,t⟩,
        ⟨lk,live,edge,c,Finmap.mem_of_lookup_eq_some ((sub _ mc).trans lz),uniq.1.1,
          apart.1,apart.2.1⟩,rfl,rfl,pr,rfl,inside⟩
    exact ih (fun _ m => incl (.tail _ m)) uniq.2.2 k _ _ live
      (by rw [slot,ite_eq_right notRoot,nx,front_eq]) (.inr ma) uniq.1.2
      (by rw [prev,ite_eq_right notRoot];exact tl)

theorem View.pair {b : Site} {c e : Cut} (v : View d dir I loc side h root xs ys)
    (ma : a ∈ xs) (mb : b ∈ ys) (eq : b.point = a.point)
    (pub : loc.locate a.point = a.addr ∨ loc.locate a.point = b.addr)
    (keep : ∀ i, i = root ∨ i ∈ addresses (xs ++ ys) → g.lookup i = h.lookup i)
    (x : Slot g root side xs a c) (y : Slot g root (!side) ys b e) :
    Pair c e g (d.base a.point) (loc.locate a.point) := by
  have nd := v.nd
  have free := v.free
  simp only [addresses,List.flatMap_append,List.mem_append,not_or,List.nodup_append] at free nd
  obtain ⟨ai,ac⟩ := Merge.in_addresses a ma
  obtain ⟨bi,_⟩ := Merge.in_addresses b mb
  have sub {i} (m : i ∈ addresses xs ∨ i ∈ addresses ys) : g.lookup i = h.lookup i :=
    keep _ (.inr (by rw [addresses,List.flatMap_append,List.mem_append];exact m))
  obtain ⟨r,z,l,k,_,m,w⟩ := v.rows a (List.mem_append_left _ ma)
  obtain ⟨t,_,lt,kt,_⟩ := v.rows b (List.mem_append_right _ mb)
  have lx := x.stored.victim
  have ly := y.stored.victim
  rw [x.addr,sub (.inl ai),l] at lx
  rw [y.addr,sub (.inr bi),lt] at ly
  rw [eq] at kt
  have skip (i) (hit : i ∈ addresses xs) : e.parent ≠ i := by
    rcases y.parent with u|u
    · exact fun z => free.1 (u ▸ z.symm ▸ hit)
    exact (nd.2.2 _ hit _ u).symm
  refine ⟨⟨x.stored,y.stored,by rw [x.addr,y.addr];exact nd.2.2 _ ai _ bi,?_,
    x.addr.symm ▸ skip _ ai,by rw [y.addr,x.cache];exact (nd.2.2 _ ac _ bi).symm,?_⟩,
    by rw [← Option.some.inj lx,k],by rw [← Option.some.inj ly,kt],
    ⟨z,_,by rw [x.cache,sub (.inl ac),m],w⟩,?_,?_,by rw [x.cache];exact skip _ ac,
    by rw [x.addr,y.addr];exact pub⟩
  · rw [y.addr]
    rcases x.parent with u|u
    · exact fun z => free.2 (u ▸ z.symm ▸ bi)
    exact nd.2.2 _ u _ bi
  · intro same
    have both : c.parent = root := by
      rcases x.parent with u|u
      · exact u
      exact (skip _ u same.symm).elim
    rw [x.field,y.field,← same,both]
    cases side <;> simp [slot,Seed.field]
  all_goals first | rw [x.field] | rw [y.field]
  all_goals unfold slot Seed.field;split_ifs <;> decide

end DCH.Unified.Merger.DirectLinks
