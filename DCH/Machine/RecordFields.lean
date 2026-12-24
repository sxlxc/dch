module

public import DCH.Machine.FramedCalls
import Mathlib.Tactic

/-! Append caller-owned fields to each record of a bounded pointer
program. A widened heap contains exactly the same allocated addresses
and stores the extra words in the physical records themselves. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine.RecordFields
open HeapFrame
open scoped Classical

abbrev Extra (K : ℕ) := ℕ→Fin K→Word

def extend (r : Fin F→Word) (x : Fin K→Word) : Fin (F+K)→Word := Fin.addCases r x

@[simp] theorem first (r : Fin F→Word) (x : Fin K→Word) (j : Fin F) : extend r x (Fin.castAdd K j)=r j := by simp [extend]
@[simp] theorem last (r : Fin F→Word) (x : Fin K→Word) (j : Fin K) : extend r x (Fin.natAdd F j)=x j := by simp [extend]

theorem blank : extend (fun _ : Fin F => .nil) (fun _ : Fin K => .nil)=fun _ => .nil := by
  funext i;exact Fin.addCases (fun j => first ..) (fun j => last ..) i

theorem write (r : Fin F→Word) (e : Fin K→Word) (j : Fin F) (v : Word) :
    extend (Function.update r j v) e=Function.update (extend r e) (Fin.castAdd K j) v := by
  funext i
  refine Fin.addCases (fun t => ?_) (fun t => ?_) i
  · by_cases eq : t=j
    · subst t;simp
    · simp [Function.update_of_ne eq,Function.update_of_ne (fun h => eq (Fin.castAdd_inj.mp h))]
  · have ne : Fin.natAdd F t≠Fin.castAdd K j := fun h => by have := congrArg Fin.val h;simp at this;omega
    simp [Function.update_of_ne ne]

def heap (e : Extra K) (h : Rows F) : Rows (F+K) :=
  Finmap.keysLookupEquiv.symm ⟨⟨h.keys,fun i => (h.lookup i).map (extend · (e i))⟩,fun i => by simp [Finmap.lookup_isSome,Finmap.mem_keys]⟩

@[simp] theorem keys (e : Extra K) (h : Rows F) : (heap e h).keys=h.keys := by simp [heap]
@[simp] theorem lookup (e : Extra K) (h : Rows F) (i : ℕ) : (heap e h).lookup i=(h.lookup i).map (extend · (e i)) := by simp [heap]

theorem put (e : Extra K) (h : Rows F) (i : ℕ) (r : Fin F→Word) :
    heap e (h.insert i r)=(heap e h).insert i (extend r (e i)) := by
  apply Finmap.ext_lookup;intro j;by_cases eq : j=i
  · subst j;simp
  · simp [Finmap.lookup_insert_of_ne _ eq]

theorem erase (e : Extra K) (h : Rows F) (i : ℕ) : heap e (h.erase i)=(heap e h).erase i := by
  apply Finmap.ext_lookup;intro j;by_cases eq : j=i
  · subst j;simp
  · simp [Finmap.lookup_erase_ne eq]

theorem congr (h : Rows F) {e e' : Extra K} (same : ∀i∈h.keys,e i=e' i) : heap e h=heap e' h := by
  apply Finmap.ext_lookup;intro i;rw [lookup,lookup];cases rec : h.lookup i with
  | none => rfl
  | some r => rw [same i (Finmap.mem_of_lookup_eq_some rec)]

def cleared (e : Extra K) (a : ℕ) : Extra K := Function.update e a (fun _ => .nil)

theorem allocate (e : Extra K) (h : Rows F) (a : ℕ) (new_ : a∉h.keys) :
    heap (cleared e a) (h.insert a (fun _ => .nil))=(heap e h).insert a (fun _ => .nil) := by
  have same : heap (cleared e a) h=heap e h := by
    apply congr h;intro i hi
    have neq : i≠a := fun eq => new_ (eq ▸ hi)
    exact Function.update_of_ne neq ..
  rw [put,same]
  simp [cleared,blank]

def fields (g : F→G) : Instruction R F L → Instruction R G L
  | .halt => .halt
  | .clear r n => .clear r n
  | .constant v r n => .constant v r n
  | .copy s r n => .copy s r n
  | .arithmetic op a b r n => .arithmetic op a b r n
  | .equal a b x y => .equal a b x y
  | .less a b x y => .less a b x y
  | .alloc r n => .alloc r n
  | .release r n => .release r n
  | .read p j r n => .read p (g j) r n
  | .write p j r n => .write p (g j) r n

def machine (M : PointerMachine) (K : ℕ) : PointerMachine :=
  ⟨M.registers,M.fields+K,M.labels,fun i => fields (Fin.castAdd K) (M.code i)⟩

def state (e : Extra K) (s : M.State) : (machine M K).State := ⟨s.pc,s.reg,heap e s.heap⟩

end DCH.PointerMachine.RecordFields
