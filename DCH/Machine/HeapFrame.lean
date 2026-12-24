module

public import DCH.Machine.RegisterBank
import Mathlib.Tactic

/-! An injective renaming of local addresses embeds a bounded-record heap
beside caller-owned records. Real scalar data and every pointer equality
are preserved. The caller frame is unchanged at each instruction. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine.HeapFrame
open scoped Classical

abbrev Rows (F : ℕ) := Finmap (fun _ : ℕ => Fin F → Word)
abbrev Names := ℕ ↪ ℕ

def word (f : Names) : Word → Word
  | .nil => .nil
  | .scalar r => .scalar r
  | .ptr i => .ptr (f i)

def row (f : Names) {α : Type*} (r : α → Word) : α → Word := fun i => word f (r i)

theorem word_inj (f : Names) : Function.Injective (word f) := by
  intro x y h; cases x <;> cases y <;> simp_all [word]

@[simp] theorem row_apply (f : Names) {α} (r : α → Word) (i : α) : row f r i=word f (r i) := rfl

theorem row_update (f : Names) {α} [DecidableEq α] (r : α → Word) (i : α) (w : Word) :
    row f (Function.update r i w)=Function.update (row f r) i (word f w) := by
  funext j;by_cases eq : j=i <;> simp [eq,Function.update_of_ne,row]

structure Embeds (f : Names) (frame h k : Rows F) : Prop where
  keys : k.keys=frame.keys∪h.keys.image f
  separate : ∀ i∈h.keys, f i∉frame.keys
  localRow : ∀ i r,h.lookup i=some r → k.lookup (f i)=some (row f r)
  callerRow : ∀ i r,frame.lookup i=some r → k.lookup i=some r

variable {f : Names} {frame h k : Rows F}

theorem Embeds.card (e : Embeds f frame h k) : k.keys.card=h.keys.card+frame.keys.card := by
  have dis : Disjoint frame.keys (h.keys.image f) := Finset.disjoint_left.mpr (by
    intro a ha hb;obtain ⟨b,old,rfl⟩ := Finset.mem_image.mp hb;exact e.separate _ old ha)
  rw [e.keys,Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ f.injective,Nat.add_comm]

theorem Embeds.member (e : Embeds f frame h k) {a : ℕ} (h : a∈h.keys) : f a∈k.keys := by
  rw [e.keys];exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)

theorem Embeds.external (e : Embeds f frame h k) {a : ℕ} (h : a∈frame.keys) : a∈k.keys := by
  rw [e.keys];exact Finset.mem_union_left _ h

private theorem key_insert (h : Rows F) (a : ℕ) (r : Fin F→Word) : (h.insert a r).keys=insert a h.keys := by
  ext i;simp [Finmap.mem_keys]

theorem Embeds.put (e : Embeds f frame h k) (a : ℕ) (r : Fin F→Word) (private_ : f a∉frame.keys) :
    Embeds f frame (h.insert a r) (k.insert (f a) (row f r)) := by
  constructor
  · rw [key_insert,key_insert,Finset.image_insert,e.keys];ext x;simp
  · intro i hi;rw [key_insert] at hi;rcases Finset.mem_insert.mp hi with rfl|h
    · exact private_
    · exact e.separate _ h
  · intro i v lookup;by_cases same : i=a
    · subst i;simp at lookup;subst v;exact Finmap.lookup_insert _
    · rw [Finmap.lookup_insert_of_ne _ same] at lookup
      rw [Finmap.lookup_insert_of_ne _ (f.injective.ne same)];exact e.localRow _ _ lookup
  · intro i v hv
    have ne : i≠f a := fun eq => private_ (eq ▸ Finmap.mem_of_lookup_eq_some hv)
    rw [Finmap.lookup_insert_of_ne _ ne]
    exact e.callerRow i v hv

theorem Embeds.erase (e : Embeds f frame h k) (a : ℕ) (private_ : f a∉frame.keys) :
    Embeds f frame (h.erase a) (k.erase (f a)) := by
  constructor
  · rw [Finmap.keys_erase,Finmap.keys_erase,Finset.image_erase f.injective,e.keys,Finset.erase_union_distrib,Finset.erase_eq_of_notMem private_]
  · intro i hi;exact e.separate i (Finset.mem_erase.mp (Finmap.keys_erase a h ▸ hi)).2
  · intro i v lookup;by_cases same : i=a
    · subst i;simp at lookup
    · rw [Finmap.lookup_erase_ne same] at lookup
      rw [Finmap.lookup_erase_ne (f.injective.ne same)];exact e.localRow _ _ lookup
  · intro i v hv
    have ne : i≠f a := fun eq => private_ (eq ▸ Finmap.mem_of_lookup_eq_some hv)
    rw [Finmap.lookup_erase_ne ne]
    exact e.callerRow i v hv

variable {M : PointerMachine}

structure StateRep (f : Names) (frame : Rows M.fields) (s t : M.State) : Prop where
  pc : t.pc=s.pc
  registers : t.reg=row f s.reg
  heap : Embeds f frame s.heap t.heap

end DCH.PointerMachine.HeapFrame
