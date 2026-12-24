module
public import DCH.Unified.Merger.DisjointCoreBack.Route
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row Mem Micro Split)
open FingerTree24Mut (Step)
open MergerBands
open scoped Classical

namespace Hull

def chain (a b : ℕ) : List ℕ → List Edge
  | [] => [(a,b)]
  | i::is_ => (a,i) :: chain i b is_

def word (b : ℕ) (xs : List ℕ) := Arena.front xs (.ptr b)
def Field (h : Heap) (i : ℕ) (j : Fin 10) (w : Word) :=
  ∃ r, h.lookup i = some r ∧ r j = w

variable {a b i : ℕ} {h : Heap} {xs : List ℕ} {es : List Edge} {j : Fin 10} {w : Word}

theorem domain (h : Heap) (es : List Edge) : (sew h es).keys = h.keys := by
  induction es generalizing h with
  | nil => rfl
  | cons e es ih => exact (ih _).trans (by simp [stitch])

theorem Field.keep {k : ℕ} {f : Fin 10} {v : Word} (p : Field h i j w)
    (off : i ≠ k ∨ j ≠ f) : Field (updField h (some k) f v) i j w := by
  obtain ⟨r,lk,e⟩ := p
  by_cases eq : i = k
  · subst i
    exact ⟨_,updField_lookup_self _ _ lk,(Function.update_of_ne (off.resolve_left (not_not.mpr rfl)) ..).trans e⟩
  exact ⟨_,(updField_lookup_ne _ _ (by simpa using Ne.symm eq)).trans lk,e⟩

theorem Field.sew (p : Field h i j w)
    (free : ∀ e ∈ es, (i ≠ e.1 ∨ j ≠ 9) ∧ (i ≠ e.2 ∨ j ≠ 8)) :
    Field (Hull.sew h es) i j w := by
  induction es generalizing h with
  | nil => exact p
  | cons e es ih =>
    obtain ⟨l,r⟩ := free e List.mem_cons_self
    exact ih ((p.keep l).keep r) fun _ m => free _ (.tail _ m)

theorem Field.set (h : Heap) (m : i ∈ h.keys) (j : Fin 10) (w : Word) :
    Field (updField h (some i) j w) i j w := by
  obtain ⟨r,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp m)
  exact ⟨_,updField_lookup_self _ _ lk,Function.update_self ..⟩

theorem ends (a b : ℕ) (xs : List ℕ) :
    (chain a b xs).map Prod.fst = a::xs ∧ (chain a b xs).map Prod.snd = xs++[b] := by
  induction xs generalizing a with
  | nil => exact ⟨rfl,rfl⟩
  | cons i is_ ih => simp [chain,(ih i).1,(ih i).2]

theorem linked {e : Edge} (mem : e ∈ es) (l : e.1 ∈ h.keys) (r : e.2 ∈ h.keys)
    (src : (es.map Prod.fst).Nodup) (dst : (es.map Prod.snd).Nodup) :
    Field (sew h es) e.1 9 (.ptr e.2) ∧ Field (sew h es) e.2 8 (.ptr e.1) := by
  induction es generalizing h with
  | nil => contradiction
  | cons z es ih =>
    obtain ⟨lp,ls⟩ := List.nodup_cons.mp src
    obtain ⟨rp,rs⟩ := List.nodup_cons.mp dst
    rcases List.mem_cons.mp mem with rfl|n
    · let g := updField h (some e.1) 9 (.ptr e.2)
      have keep : Field (stitch h e) e.1 9 (.ptr e.2) :=
        (Field.set h l 9 (.ptr e.2)).keep (f:=8) (.inr (by decide))
      have save : Field (stitch h e) e.2 8 (.ptr e.1) :=
        Field.set g (by unfold g;rw [updField_keys];exact r) 8 _
      refine ⟨keep.sew (es:=es) ?_,save.sew (es:=es) ?_⟩
      · exact fun q m => ⟨.inl (fun e => lp (e.symm ▸ List.mem_map_of_mem m)),.inr (by decide)⟩
      exact fun q m => ⟨.inr (by decide),.inl (fun e => rp (e.symm ▸ List.mem_map_of_mem m))⟩
    exact ih (h:=stitch h z) n (by simpa [stitch]) (by simpa [stitch]) ls rs

structure Line (h : Heap) (a b : ℕ) (xs : List ℕ) : Prop where
  nd : (a::(xs++[b])).Nodup
  live : ∀ i ∈ a::(xs++[b]), i ∈ h.keys

theorem Line.links (p : Line h a b xs) {e : Edge} (m : e ∈ chain a b xs) :
    Field (sew h (chain a b xs)) e.1 9 (.ptr e.2) ∧
    Field (sew h (chain a b xs)) e.2 8 (.ptr e.1) := by
  have sub : List.Sublist (a::xs) (a::(xs++[b])) := .cons_cons _ (List.sublist_append_left ..)
  apply linked m
  · apply p.live;apply sub.subset;rw [← (ends a b xs).1];exact List.mem_map_of_mem m
  · apply p.live;apply List.mem_cons_of_mem;rw [← (ends a b xs).2];exact List.mem_map_of_mem m
  · rw [(ends a b xs).1];exact p.nd.sublist sub
  rw [(ends a b xs).2];exact (List.nodup_cons.mp p.nd).2

end Hull

end DCH.Unified.Merger.DisjointCoreBack
