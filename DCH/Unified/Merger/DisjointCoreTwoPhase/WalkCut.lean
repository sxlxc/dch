module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.GeometricInput
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open SplitterIO (Entries)
open Dispatch Fusion
open scoped Classical

private theorem first_cache {xs : Entries} {w : Word} (m : w ∈ xs.map Prod.snd) :
    ∃ pre x tail, xs = pre ++ x :: tail ∧ w = x.2 ∧ ∀ y ∈ pre, y.2 ≠ x.2 := by
  induction xs with
  | nil => cases m
  | cons a xs ih =>
    by_cases hit : w = a.2
    · exact ⟨[],a,xs,rfl,hit,by simp⟩
    obtain ⟨pre,x,tail,rfl,rfl,no⟩ := ih ((List.mem_cons.mp m).resolve_left hit)
    exact ⟨a::pre,x,tail,rfl,rfl,fun y my => (List.mem_cons.mp my).elim
      (fun eq => eq.symm ▸ Ne.symm hit) (no y)⟩

structure WalkCut (z : SiteData) (back : Bool) (target : Word) where
  pre : Entries
  x : ℝ × Word
  tail : Entries
  ks : List ℝ
  vs : List Loc
  target_eq : target = x.2
  live : x.2 ≠ .nil
  first : ∀ y ∈ pre, y.2 ≠ x.2
  cut : z.entries = traversal back (pre ++ x::tail)
  length : z.keys.length = z.inner.length
  rest : ks.zip (vs.map fun v => Word.ptr v.cache) = traversal back tail
  size : ks.length = vs.length
  sub : vs.Sublist z.inner

theorem walkCut_of_cache {z : SiteData} {target : Word} (back : Bool)
    (len : z.keys.length = z.inner.length) (found : ∃ v ∈ z.inner, target = .ptr v.cache) :
    Nonempty (WalkCut z back target) := by
  obtain ⟨v,m,rfl⟩ := found
  have payload : z.entries.map Prod.snd = z.inner.map (fun u => Word.ptr u.cache) :=
    List.map_snd_zip (by simp [len])
  have hit : Word.ptr v.cache ∈ (traversal back z.entries).map Prod.snd := by
    have h := List.mem_map_of_mem (f:=fun u : Loc => Word.ptr u.cache) m
    cases back <;> simpa [traversal,List.map_reverse,payload] using h
  obtain ⟨pre,x,tail,eq,key,first⟩ := first_cache hit
  have cut : z.entries = traversal back (pre ++ x::tail) := by
    rw [← eq];cases back <;> simp [traversal]
  have sub : (traversal back tail).Sublist z.entries := by
    rw [cut]
    have h : tail.Sublist (pre ++ x::tail) :=
      (List.sublist_cons_self _ _).trans (List.sublist_append_right ..)
    cases back
    · exact h
    exact h.reverse
  have cols := sub.map Prod.snd
  rw [payload] at cols
  obtain ⟨vs,inner,rest⟩ := List.sublist_map_iff.mp cols
  exact ⟨pre,x,tail,_,vs,key,by rw [← key];simp,first,cut,len,(List.zip_of_prod rfl rest).symm,
    by simpa using congrArg List.length rest,inner⟩

theorem Dispatch.Popped.target {s u z p q l r w} (pop : Popped (Phase.ready s w) u z p q l r w)
    (sep : z.addr ≠ z.lo.addr ∧ z.addr ≠ z.hi.addr ∧ z.lo.addr ≠ z.hi.addr) (b : Bool) :
    Walk.target u z b = Walk.target s z b := by
  have ne : (boundary z b).addr ≠ z.addr := by cases b;exact sep.1.symm;exact sep.2.1.symm
  rw [Walk.target,field,pop.heap,Finmap.lookup_insert_of_ne _ ne]
  rfl

theorem Dispatch.walk_open {z b} (tag : action z = .walk b) :
    z.closed = false ∧ (boundary z b).kind = .inverted := by
  have inv : z.lo.kind = .inverted ∨ z.hi.kind = .inverted := by
    by_contra! h
    have ne (k : Kind) (d : k ≠ .inverted) : k.code ≠ Kind.inverted.code := by
      cases k <;> norm_num [Kind.code]; contradiction
    simp only [action,choose,ne _ h.1,ne _ h.2,Word.scalar.injEq,ite_false] at tag
    split_ifs at tag
  have op : z.closed = false := Bool.eq_false_iff.mpr fun h =>
    by have := ((inverted_dispatch inv).1 h).symm.trans tag;contradiction
  obtain ⟨a,e,k⟩ := (inverted_dispatch inv).2 op
  cases e.symm.trans tag
  exact ⟨op,k⟩

theorem TwoPhaseInput.walk_cut {s d J G old xs I K side pivot L flip extra z b}
    (h : TwoPhaseInput s d J G old xs I K side pivot L flip extra)
    (m : z ∈ xs) (tag : action z = .walk b) :
    z.closed = false ∧ (Walk.target s z b = .nil ∨ Nonempty (WalkCut z b (Walk.target s z b))) := by
  refine ⟨(walk_open tag).1,or_iff_not_imp_left.mpr fun live => ?_⟩
  exact walkCut_of_cache b (h.sites z m).length (h.walk z m b tag live)

end DCH.Unified.Merger.DisjointCoreTwoPhase
