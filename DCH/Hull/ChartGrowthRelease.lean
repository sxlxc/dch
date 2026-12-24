module

public import DCH.Hull.ChartGrowthLoop
import Mathlib.Tactic

/-! Reclaim the entire old chart after replay. The new chart and caller
frame are separate parts of the result, even for interleaved addresses. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth
open PointerMachine HeapFrame Parametric
open Merger.Physical.BridgeCode
open scoped Classical

variable {K : ℕ} {H : Type} {D : ℕ → ℕ} {hp : Parametric.Heap H D} {X : Index hp}

variable {old data frame : Rows 6}

theorem Entries.extend {ps w} (entries : Entries old w ps) (frame : Rows 6) :
    Entries (old ∪ frame) w ps := by
  induction ps generalizing w with
  | nil => exact entries
  | cons p ps ih =>
    obtain ⟨i,row,ptr,rd,x,y,tail⟩ := entries
    exact ⟨i,row,ptr,(Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd)).trans rd,x,y,ih tail⟩

private theorem free {xs : List ℕ} (cover : xs.toFinset=old.keys) (dis : old.Disjoint frame)
    (distinct : data.Disjoint (old ∪ frame)) :
    Arena.clearedRows (data ∪ (old ∪ frame)) xs = data ∪ frame := by
  apply Finmap.ext_lookup
  intro i
  have inside : i∈xs ↔ i∈old := by rw [←List.mem_toFinset,cover,Finmap.mem_keys]
  rw [Arena.clearedRows_lookup]
  by_cases h : i∈data
  · have miss : i∉xs := fun hi => distinct i h (Finmap.mem_union.mpr (.inl (inside.mp hi)))
    rw [ite_eq_right miss,Finmap.lookup_union_left h,Finmap.lookup_union_left h]
  rw [Finmap.lookup_union_right h,Finmap.lookup_union_right h]
  by_cases ho : i∈old
  · rw [ite_eq_left (inside.mpr ho),Finmap.lookup_eq_none.mpr (dis i ho)]
  rw [ite_eq_right (mt inside.mp ho),Finmap.lookup_union_right ho]

def dispose (K : ℕ) : Code K :=
  .seq (io 0) ((Assignment.clear (aux 3)).routine 6) (Arena.sweepFrom (9+K) 4 5)

theorem dispose_runs (s : Buffer K) (union : s.heap=data ∪ (old ∪ frame))
    (dis : old.Disjoint frame) (distinct : data.Disjoint (old ∪ frame))
    (xs : List ℕ) (chain : Arena.SpineAt (F:=4) 5 old xs)
    (nd : xs.Nodup) (cover : xs.toFinset=old.keys) (first : s.reg (aux 0)=Arena.front xs .nil) :
    ∃ t,(dispose K).Runs s t (4*old.keys.card+3) s.size ∧
      t.heap=data ∪ frame ∧ t.base.extra=s.base.extra := by
  let a := s.put (aux 3) .nil
  have clear : ((Assignment.clear (aux 3)).routine 6).Runs s a 1 s.size :=
    Assignment.runs (a:=.clear (aux 3)) (s:=s) rfl
  have spine : Arena.SpineAt (F:=4) 5 a.heap xs := by
    clear nd cover first
    induction xs with
    | nil => trivial
    | cons i xs ih =>
      obtain ⟨⟨v,rd,link⟩,tail⟩ := chain
      have mem := Finmap.mem_of_lookup_eq_some rd
      have absent : i∉data := fun h => distinct _ h (Finmap.mem_union.mpr (.inl mem))
      refine ⟨⟨v,?_,link⟩,ih tail⟩
      change s.heap.lookup i=some v
      rw [union,Finmap.lookup_union_right absent,Finmap.lookup_union_left mem,rd]
  obtain ⟨t,go,heap,_,_,held⟩ := Arena.sweepFrom_runs 5 a xs nd spine
    (by simpa [a,Arena.head,aux,Store.put,Function.update] using first) (Function.update_self ..)
  have len : xs.length=old.keys.card := by rw [←cover,List.toFinset_card_of_nodup nd]
  have run := Routine.seq_runs (io 0) clear go
  refine ⟨t,run.mono (by omega) (max_le le_rfl le_rfl),?_,?_⟩
  · change t.heap=Arena.clearedRows s.heap xs at heap
    rw [heap,union,free cover dis distinct]
  · funext i
    exact (held (Fin.natAdd 9 i)).trans (Function.update_of_ne (private_aux i 3) ..)

end DCH.Primal.Physical.ChartIndex.Growth
