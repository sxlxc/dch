module

public import DCH.Merger.Machine.RangeOutput
import Mathlib.Tactic

/-! Publication marks belong to stable coordinate handles. Updating a
mark while the output spine is being allocated commutes with erasure
of precisely the caller's temporary nodes. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.MarkStorage
open PointerMachine FingerTree.Code SourceSplice
open Publish (Allocated)

def mark (h : Storage) (a : ℕ) := setField h a 2 (.ptr a)

theorem commute (h : Storage) (a i : ℕ) (row : Fin 9 → Word) (neq : i≠a) :
    mark (h.insert i row) a=(mark h a).insert i row := by
  unfold mark setField
  rw [Finmap.lookup_insert_of_ne _ neq.symm]
  split
  · rfl
  · apply Finmap.ext_lookup; intro j
    by_cases eq : j=i
    · subst j; simp [Finmap.lookup_insert_of_ne,neq]
    · by_cases e : j=a
      · subst j; simp [Finmap.lookup_insert_of_ne,neq.symm]
      · simp [Finmap.lookup_insert_of_ne,eq,e]

theorem allocated {base h xs} (al : Allocated base h xs) (a : ℕ) (live : a∈base.keys) :
    Allocated (mark base a) (mark h a) xs := by
  induction al with
  | nil => exact .nil
  | @push h ids al i row fresh ih =>
    obtain ⟨r,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp live))
    have hLive : a∈h.keys := Finmap.mem_of_lookup_eq_some (al.lookup lk)
    have sep : i≠a := fun e => fresh (e ▸ hLive)
    rw [commute _ _ _ _ sep]
    exact .push ih _ _ (by simpa only [mark,set_keys] using fresh)

theorem nodes {N} {code : Link.Bytecode N} {start : Fin N} {h w ids xs} (s : Nodes (standard code start) h w ids xs) (a : ℕ) :
    Nodes (standard code start) (mark h a) w ids xs := by
  induction s with
  | nil => exact .nil
  | @cons n handle row ns as lk payload_ rest ih =>
    by_cases eq : n=a
    · subst n
      have same : (mark h a).lookup a=some (Function.update row 2 (.ptr a)) := by simp [mark,setField,lk]
      apply Nodes.cons same

      · change Function.update row 2 (.ptr a) 0=.ptr handle
        change row 0=.ptr handle at payload_
        simpa [Function.update] using payload_
      · change Nodes (standard code start) (mark h a) (Function.update row 2 (.ptr a) 1) ns as
        change Nodes (standard code start) (mark h a) (row 1) ns as at ih
        simpa [Function.update] using ih
    · have same : (mark h a).lookup n=some row := by
        unfold mark setField; split <;> simp_all [Finmap.lookup_insert_of_ne]
      exact .cons same payload_ ih

end DCH.Merger.Physical.MarkStorage
