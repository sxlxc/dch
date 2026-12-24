module

public import DCH.Splitter.ProbeDynamicRange
import Mathlib.Tactic

/-! Build and concatenate by end updates. Only the shorter side is drained, and only when its size is covered by the fresh block. Both the traversal of every transferred element and the rebalancing work enter the bill. -/
@[expose] public section
noncomputable section
namespace DCH.OracleArray.ProbeTree.Junction
open Merger ProtectedSearch TreeSplitter
open scoped Classical

namespace Dynamic
variable {α : Type} {h : ℕ}

variable {s t : Tower α 0}

def prepend (xs : List α) (t : Tower α 0) :=
  let z := many false (xs.map leaf) t
  (z.1,z.2+xs.length+1)

def append (t : Tower α 0) (xs : List α) :=
  let z := many true (xs.reverse.map leaf) t
  (z.1,z.2+2*xs.length+2)

theorem prepend_spec (xs : List α) (t : Tower α 0) :
    items (prepend xs t).1=xs++items t ∧
      (prepend xs t).2+bank (prepend xs t).1≤bank t+5*xs.length+2 := by
  obtain ⟨eq,cost⟩ := many_spec false (xs.map leaf) t
  simp only [prepend,items,eq,List.map_append,List.map_map]
  rw [List.length_map] at cost
  exact ⟨by simp [Function.comp_def,leaf],by omega⟩

theorem append_spec (t : Tower α 0) (xs : List α) :
    items (append t xs).1=items t++xs ∧
      (append t xs).2+bank (append t xs).1≤bank t+6*xs.length+3 := by
  obtain ⟨eq,cost⟩ := many_spec true (xs.reverse.map leaf) t
  have flip := view_flip true (many true (xs.reverse.map leaf) t).1
  rw [eq,List.reverse_append,←view_flip,Bool.not_true,←List.map_reverse,List.reverse_reverse] at flip
  simp only [append,items,flip,List.map_append,List.map_map]
  rw [List.length_map,List.length_reverse] at cost
  exact ⟨by simp [Function.comp_def,leaf],by omega⟩

def build (xs : List α) := prepend xs .empty

theorem build_spec (xs : List α) :
    items (build xs).1=xs ∧ (build xs).2+bank (build xs).1≤5*xs.length+2 := by
  simpa only [build,items,view,List.map_nil,List.append_nil,bank,Nat.zero_add] using
    prepend_spec xs .empty

inductive Drain : Tower α 0 → List α → ℕ → Prop
  | stop {s t k} (empty : pop false s=(none,t,k)) : Drain s [] k
  | take {s t k x xs j} (head : pop false s=(some x,t,k))
      (tail : Drain t xs j) : Drain s (x.lo::xs) (k+j+1)

theorem drain (s : Tower α 0) : ∃k,Drain s (items s) k ∧ k≤bank s+5*(items s).length+1 := by
  obtain ⟨none_,seq,cost⟩ := pop_spec false s
  obtain ⟨hd,t,k,eq⟩ : ∃hd t k,pop false s=(hd,t,k) := by
    obtain ⟨x,y,z⟩ := pop false s
    exact ⟨x,y,z,rfl⟩
  rw [eq] at none_ seq cost
  cases hd with
  | none =>
    obtain ⟨e,_,fee⟩ := none_ rfl
    rw [e] at eq ⊢
    exact ⟨_,.stop eq,by dsimp only at fee;omega⟩
  | some x =>
    have same : items s=x.lo::items t := by rw [items,seq];rfl
    obtain ⟨_,run,bill⟩ := drain t
    rw [same,List.length_cons]
    exact ⟨_,.take eq run,by dsimp only at cost;omega⟩
termination_by (items s).length
decreasing_by rw [same,List.length_cons];omega

inductive Merge (s t : Tower α 0) : Tower α 0 → ℕ → Prop
  | left {xs k} (run : Drain s xs k) :
      Merge s t (prepend xs t).1 (k+(prepend xs t).2+1)
  | right {xs k} (run : Drain t xs k) :
      Merge s t (append s xs).1 (k+(append s xs).2+1)

theorem merge (s t : Tower α 0) :
    ∃u k,Merge s t u k ∧ items u=items s++items t ∧
      k+bank u≤bank s+bank t+11*min (items s).length (items t).length+5 := by
  rcases le_total (items s).length (items t).length with le|le
  · obtain ⟨k,go,paid⟩ := drain s
    obtain ⟨eq,cost⟩ := prepend_spec (items s) t
    exact ⟨_,_,.left go,eq,by omega⟩
  · obtain ⟨k,go,paid⟩ := drain t
    obtain ⟨eq,cost⟩ := append_spec s (items t)
    exact ⟨_,_,.right go,eq,by omega⟩

end Dynamic

end DCH.OracleArray.ProbeTree.Junction
