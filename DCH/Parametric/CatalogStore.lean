module

public import DCH.Parametric.ChunkCarries
public import DCH.Parametric.OuterCalls

/-! The physical primary-slot table and its corresponding chunk catalogs.
Insertions clear all retired slots and install the new catalog with the
same slot as the primary. Deletion edits only its addressed catalog. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog

open Kinetic Tournament ChainTree IntervalTree Cslib.Algorithms.Lean
open scoped Classical

structure Store {σ} (rep : σ → Merger.Inputs → Merger.LocatorTable → Prop) (d : ℕ) where
  head : Head rep d
  chunks : Cache Tree d
  fresh : ℕ

def Store.Valid {σ rep dep} (h : ℕ) (s : Store (σ := σ) rep dep) :=
  ∀ i, Represents (s.chunks.get i) (s.head.blocks.get i).lines h

def putCatalog {d} (c : Cache Tree d) (ids : List (Route d)) (r : Route d) (t : Tree) : TimeM ℕ (Cache Tree d) := do
  let gone ← c.install (fun _ => none) ids
  gone.put r t

theorem putCatalog_ok {d} (c : Cache Tree d) (ids : List (Route d)) (r : Route d) (t : Tree) :
    let z := putCatalog c ids r t
    (∀ i, z.ret.get i = if i=r then t else if i ∈ ids then none else c.get i) ∧
      z.time=(3*d+1)*(ids.length+1) := by
  obtain ⟨vals,time⟩ := c.install_spec (fun _ => none) ids
  simp [putCatalog,Cache.get_put,vals,Cache.put_time,time,Nat.mul_add]

structure Added {σ} (rep : σ → Merger.Inputs → Merger.LocatorTable → Prop) (d : ℕ) where
  store : Store rep d
  primary : Insertion rep d
  singleton : Patch
  joins : List Promotion

def Store.add {σ ops rep φ C d} (hs : Merger.Spec (σ := σ) ops rep φ C) (g h : ℕ) (s : Store rep d) (p : Point) :
    TimeM ℕ (Option (Added rep d)) :=
  let head := s.head.insert hs g p
  let sel := plan g s.head.ranks
  match head.ret,sel.retired++s.head.free with
  | some ins,dest::_ =>
    let start := build s.fresh h [p]
    let pubs := publish h s.chunks start.ret.next start.ret.tree s.head.ranks ins.births
    let out := putCatalog s.chunks sel.retired dest pubs.tree
    ⟨some ⟨⟨ins.head,out.ret,pubs.next⟩,ins,start.ret,pubs.changes⟩,
      head.time+start.time+pubs.time+out.time+2*(sel.retired.length+sel.levels+1)+sel.first.length+4⟩
  | _,_ => ⟨none,head.time+1⟩

theorem empty_rep (h : ℕ) : Represents none ∅ h := by
  refine ⟨?_,by intro c hc; contradiction⟩
  have empty : UpperChain ∅ = [] := List.eq_nil_iff_forall_not_mem.mpr
    (fun _ m => Finset.notMem_empty _ (upperVertices_subset _ (mem_upperChain.mp m)))
  exact empty.symm

theorem single_chain (p : Point) : UpperChain {p} = [p] := by
  obtain ⟨r⟩ := rightAnswer_exists ({p} : Finset Point) (Finset.singleton_nonempty p) 0
  have member := mem_upperChain.mpr (r.rightActive.vertex r.stored)
  rw [Finset.mem_singleton.mp r.stored] at member
  have sorted := upperChain_increasing {p}
  obtain ⟨l,u,parts⟩ := List.append_of_mem member
  have other (q) (m : q ∈ UpperChain {p}) : q=p := Finset.mem_singleton.mp (upperVertices_subset _ (mem_upperChain.mp m))
  have left : l=[] := List.eq_nil_iff_forall_not_mem.mpr (fun q m => by
    have same := other q (parts ▸ List.mem_append_left _ m); subst q
    rw [parts] at sorted; exact ((List.pairwise_append.mp sorted).2.2 p m p List.mem_cons_self).false)
  have right : u=[] := List.eq_nil_iff_forall_not_mem.mpr (fun q m => by
    have same := other q (parts ▸ List.mem_append_right _ (List.mem_cons_of_mem _ m)); subst q
    rw [parts] at sorted; exact ((List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1 p m).false)
  simpa [left,right] using parts

structure Removed {σ} (rep : σ → Merger.Inputs → Merger.LocatorTable → Prop) (d : ℕ) where
  store : Store rep d
  primary : Deletion rep d
  patch : Option Patch

def Store.remove {σ ops rep φ C d} (hs : Merger.Spec (σ := σ) ops rep φ C) (h : ℕ)
    (s : Store rep d) (own : s.head.Owned) (i : Address) : TimeM ℕ (Option (Removed rep d)) :=
  let z := s.head.erase hs own i
  match z.ret with
  | none => ⟨none,z.time+1⟩
  | some del =>
    if del.hit then
      let patch := update (s.chunks.get del.slot) s.fresh h del.point del.exposed
      let write := s.chunks.put del.slot patch.ret.tree
      ⟨some ⟨⟨del.head,write.ret,patch.ret.next⟩,del,some patch.ret⟩,z.time+patch.time+write.time+d+4⟩
    else ⟨some ⟨⟨del.head,s.chunks,s.fresh⟩,del,none⟩,z.time+2⟩

end DCH.Parametric.Outer.Catalog
