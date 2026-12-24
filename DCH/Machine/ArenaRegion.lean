module

public import DCH.Machine.ArenaProgram
public import DCH.Machine.Protected
import Mathlib.Tactic

/-! The ownership list partitions a physical heap into one mutable region
and an arbitrary collection of live caller addresses. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine.Arena
open HeapFrame RecordFields Protection
open scoped Classical

structure Region (D : Finset ℕ) (h : Rows F) (e : Extra 2) (xs : List ℕ) : Prop where
  nodup : xs.Nodup
  keys : xs.toFinset=h.keys\D
  thread : Thread e .nil xs .nil

theorem Region.mem {D h e xs} (reg : Region (F:=F) D h e xs) (i : ℕ) : i∈xs ↔ i∈h.keys ∧ i∉D := by
  rw [←List.mem_toFinset,reg.keys,Finset.mem_sdiff]

theorem Region.resident {D h e xs} (reg : Region (F:=F) D h e xs) : Resident h e xs :=
  ⟨reg.nodup,fun {_} hi => Finmap.mem_keys.mp ((reg.mem _).mp hi).1,reg.thread⟩

theorem Region.insert {D h e xs a} (reg : Region (F:=F) D h e xs) (fresh : a∉h.keys) (miss : a∉D) (v : Fin F→Word) :
    Region D (h.insert a v) (inserted e xs a) (a::xs) ∧ ∀j∈D,inserted e xs a j=e j := by
  have new_ : a∉xs := fun hi => fresh ((reg.mem _).mp hi).1
  refine ⟨⟨List.nodup_cons.mpr ⟨new_,reg.nodup⟩,?_,insert_thread reg.thread reg.nodup new_⟩,?_⟩
  · ext j
    simp only [List.toFinset_cons,Finset.mem_insert,Finset.mem_sdiff,Finmap.mem_keys,Finmap.mem_insert,
      reg.keys]
    grind [Finmap.mem_keys]
  · intro j hj
    have ne : Word.ptr j≠front xs .nil := fun eq => ((reg.mem _).mp (front_mem eq)).2 hj
    exact (setLink_away _ _ _ _ ne).trans (Function.update_of_ne (fun (eq : j=a) => miss (eq ▸ hj)) ..)

theorem Region.erase {D h e a pre post} (reg : Region (F:=F) D h e (pre++a::post)) :
    Region D (h.erase a) (unlinked e pre post) (pre++post) ∧ ∀j∈D,unlinked e pre post j=e j := by
  obtain ⟨l,r,sep⟩ := List.nodup_append.mp reg.nodup
  have lp : a∉pre := fun hi => sep a hi a (.head _) rfl
  have rp := (List.nodup_cons.mp r).1
  have sub : List.Sublist (pre++post) (pre++a::post) := (List.Sublist.cons a (List.Sublist.refl post)).append_left pre
  refine ⟨⟨reg.nodup.sublist sub,?_,unlink_thread reg.thread reg.nodup⟩,?_⟩
  · ext j
    have rep := reg.mem j
    simp only [List.mem_toFinset,List.mem_append,List.mem_cons,Finset.mem_sdiff,Finmap.keys_erase,Finset.mem_erase] at *
    grind
  · intro j hj
    have hl : Word.ptr j≠back pre .nil := fun eq => ((reg.mem _).mp (List.mem_append_left _ (back_mem eq))).2 hj
    have hr : Word.ptr j≠front post .nil := fun eq => ((reg.mem _).mp (List.mem_append_right _ (.tail a (front_mem eq)))).2 hj
    exact (setLink_away _ _ _ _ hr).trans (setLink_away _ _ _ _ hl)

theorem Region.of_owned {h : Rows F} {e xs} (owned : Owned h e xs) : Region ∅ h e xs :=
  ⟨owned.1,by simpa using owned.2.1,owned.2.2⟩

end DCH.PointerMachine.Arena
