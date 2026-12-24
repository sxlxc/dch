module
public import DCH.Unified.Merger.DisjointCore.BuildLane
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

namespace InitLane
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Mem Micro Code Split bit)
open FingerTree24Mut (Step)
open PerturbCmp
open CertRefine.PerturbBridge (guardPt wrap)
variable {d : Directory} {b : Bool} {a f h : Heap} {vs : List Loc} {s : Mem}

open SymbolicCreate (HeapSub)

def LinksPreserved (h k : Heap) := ∀ i r, h.lookup i = some r →
  ∃ q, k.lookup i = some q ∧ q 1 = r 1 ∧ q 2 = r 2 ∧ q 9 = r 9

private theorem insert_sub {k : Heap} {r : Row} {i : ℕ} (sub : HeapSub h k)
    (lk : k.lookup i = some r) : HeapSub (h.insert i r) k := by
  intro j z read
  by_cases e : j = i
  · subst j
    rw [Finmap.lookup_insert] at read
    exact lk.trans read
  rw [Finmap.lookup_insert_of_ne _ e] at read
  exact sub _ _ read

theorem ownPair {w : Word} {r q : Row} {i j : ℕ}
    (own : locators.owns w h) (fresh : i ∉ h) (free : j ∉ h) (ne : i ≠ j)
    (one : r 1 = w) (two : r 2 = .ptr j) (nine : q 9 = .nil) :
    locators.owns (.ptr i) ((h.insert i r).insert j q) := by
  let c := (∅ : Heap).insert j q
  have single : leaf.owns (.ptr j) c := by
    change Chain Fields.empty 9 (.ptr j) _
    rw [← Finmap.empty_union (s₁:=c)]
    exact Chain.cons (a:=∅) (b:=∅) (r:=q) rfl (nine ▸ Chain.nil)
      Finmap.notMem_empty (TieBookWrapper.emptySep _)
  have sep : c.Disjoint (h.insert i r) := by
    intro l m n
    have e : l = j := (Finmap.mem_insert.mp m).resolve_right Finmap.notMem_empty
    subst l
    exact (Finmap.mem_insert.mp n).elim ne.symm free
  have eq : (h.insert i r).insert j q = c ∪ h.insert i r := by
    unfold c;rw [← Finmap.insert_union,Finmap.empty_union]
  rw [eq]
  refine Chain.cons (a:=c) (b:=h) (r:=r) ?_ (one ▸ own) fresh sep
  exact ⟨c,∅,Finmap.union_empty.symm,rows_disjoint_comm (TieBookWrapper.emptySep _),two ▸ single,rfl⟩

theorem Back.owned {w : Word} {k g : Heap} (old : Back d b h w vs) (keep : LinksPreserved h k)
    (tail : List Loc) (own : locators.owns w g) (ptr : w = first tail)
    (sep : h.Disjoint g) (sub : HeapSub g k) :
    ∃ z, locators.owns (first (vs.reverse ++ tail)) z ∧ z.keys = h.keys ∪ g.keys ∧ HeapSub z k := by
  induction old generalizing g tail with
  | nil => exact ⟨g,ptr ▸ own,by simp,sub⟩
  | @add h w v vs _ fr fresh _ _ _ ih =>
    have ne : v.addr ≠ v.cache := fun e => fresh (Finmap.mem_insert.mpr (.inl e))
    obtain ⟨r,rl,one,two,_⟩ := keep v.addr _ (Finmap.lookup_insert _)
    obtain ⟨q,ql,_,_,nine⟩ := keep v.cache _ ((Finmap.lookup_insert_of_ne _ ne.symm).trans
      (Finmap.lookup_insert _))
    have ng := sep v.addr (Finmap.mem_insert.mpr (.inl rfl))
    have cg := sep v.cache (Finmap.mem_insert.mpr (.inr (Finmap.mem_insert.mpr (.inl rfl))))
    have next_ := ownPair (r:=r) (q:=q) own ng cg ne one two nine
    have back : LinksPreserved h k := by
      intro i z lk
      have m := Finmap.mem_of_lookup_eq_some lk
      have e : i ≠ v.addr := fun e => fresh (Finmap.mem_insert.mpr (.inr (e ▸ m)))
      have f : i ≠ v.cache := fun e => fr (e ▸ m)
      exact keep _ _ ((Finmap.lookup_insert_of_ne _ e).trans ((Finmap.lookup_insert_of_ne _ f).trans lk))
    have away : h.Disjoint ((g.insert v.addr r).insert v.cache q) := by
      intro j m n
      rcases Finmap.mem_insert.mp n with rfl|n
      · exact fr m
      rcases Finmap.mem_insert.mp n with rfl|n
      · exact fresh (Finmap.mem_insert.mpr (.inr m))
      exact sep _ (Finmap.mem_insert.mpr (.inr (Finmap.mem_insert.mpr (.inr m)))) n
    obtain ⟨z,hz,keys,ext⟩ := ih back (v::tail) next_ rfl away (insert_sub (insert_sub sub rl) ql)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    refine ⟨_,hz,keys.trans ?_,ext⟩
    simp only [keys_insert_eq]
    ext i
    simp only [Finset.mem_union,Finset.mem_insert]
    tauto

end InitLane

end DCH.Unified.Merger.DisjointCore
