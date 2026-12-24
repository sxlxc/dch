module

public import DCH.Machine.ArenaCall
import Mathlib.Tactic

/-! Project physical records back to their ordinary fields. This lets a
client call an instrumented routine in any existing native caller heap. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine.Arena
open HeapFrame RecordFields
open scoped Classical

def dataFields (r : Fin (F+2)→Word) := fun i : Fin F => r (Fin.castAdd 2 i)
def linkFields (r : Fin (F+2)→Word) := fun j : Fin 2 => r (Fin.natAdd F j)

def project (h : Rows (F+2)) : Rows F :=
  Finmap.keysLookupEquiv.symm ⟨⟨h.keys,fun i => (h.lookup i).map dataFields⟩,
    fun i => by simp [Finmap.lookup_isSome,Finmap.mem_keys]⟩

def metadata (h : Rows (F+2)) : Extra 2 := fun i => ((h.lookup i).map linkFields).getD (fun _ => .nil)

@[simp] theorem project_keys (h : Rows (F+2)) : (project h).keys=h.keys := by simp [project]
@[simp] theorem project_lookup (h : Rows (F+2)) (i : ℕ) : (project h).lookup i=(h.lookup i).map dataFields := by simp [project]

theorem heap_project (h : Rows (F+2)) : heap (metadata h) (project h)=h := by
  apply Finmap.ext_lookup;intro i
  cases rd : h.lookup i with
  | none => simp [rd]
  | some row =>
    simp only [lookup,project_lookup,rd,Option.map_some,Option.some.injEq,metadata,Option.getD_some]
    funext j;refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · exact first ..
    · exact last ..

@[simp] theorem project_heap (e : Extra 2) (h : Rows F) : project (heap e h)=h := by
  apply Finmap.ext_lookup;intro i;cases rd : h.lookup i with
  | none => simp [rd]
  | some r => simp only [project_lookup,lookup,rd,Option.map_some,Option.some.injEq];funext j;exact first ..

theorem metadata_heap {e : Extra 2} {h : Rows F} {a} (live : a∈h.keys) : metadata (heap e h) a=e a := by
  obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp live)
  simp only [metadata,lookup,rd,Option.map_some,Option.getD_some];funext j;exact last ..

structure Managed (h : Rows (F+2)) (xs : List ℕ) : Prop where
  nodup : xs.Nodup
  live : xs.toFinset⊆h.keys
  thread : Thread (metadata h) .nil xs .nil

theorem View.managed {D a s e xs} (view : View (R:=R) (F:=F) D a s e xs) : Managed s.heap xs := by
  rw [view.heap]
  refine ⟨view.region.nodup,?_,view.region.thread.mono (fun i hi => metadata_heap ((view.region.mem i).mp hi).1)⟩
  intro i hi;rw [RecordFields.keys];exact ((view.region.mem _).mp (List.mem_toFinset.mp hi)).1

theorem Managed.view {R F D} {s : Mem R F} {xs} (ok : Managed s.heap xs) (part : xs.toFinset=s.heap.keys\D)
    (first : s.reg (head R)=front xs .nil) (zero : s.reg (null R)=.nil) :
    View D ⟨fun r => s.reg (port r), project s.heap⟩ s (metadata s.heap) xs :=
  ⟨⟨ok.nodup,by simpa only [project_keys] using part,ok.thread⟩,(heap_project _).symm,fun _ => rfl,first,zero⟩

theorem Managed.sweep {s : Mem R F} {xs} (ok : Managed s.heap xs) (first : s.reg (head R)=front xs .nil)
    (zero : s.reg (null R)=.nil) :
    ∃ t,(sweep R F).Runs s t (4*xs.length+1) s.size ∧ t.heap=clearedRows s.heap xs ∧
      t.reg (head R)=.nil ∧ t.reg (null R)=.nil ∧ ∀r,t.reg (port r)=s.reg (port r) := by
  apply sweep_runs s xs ok.nodup _ first zero
  rw [←heap_project s.heap]
  apply spine_of_thread ok.thread
  intro i hi;apply Finmap.mem_keys.mp
  rw [project_keys];exact ok.live (List.mem_toFinset.mpr hi)

theorem clearedRows_lookup (h : Rows F) (xs : List ℕ) (i : ℕ) :
    (clearedRows h xs).lookup i=if i∈xs then none else h.lookup i := by
  induction xs generalizing h with
  | nil => simp [clearedRows]
  | cons a xs ih =>
    change (clearedRows (h.erase a) xs).lookup i=_
    rw [ih];by_cases eq : i=a
    · subst i;simp
    · simp [eq,Finmap.lookup_erase_ne eq]

end DCH.PointerMachine.Arena
