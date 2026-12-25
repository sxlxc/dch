module

public import DCH.Opaque.Assign

/-! Release clears all of the virtual cell's outgoing references while
the cell is still owned. Unlinking from the live list drops its final
ownership reference. A retained name keeps its now empty slot. -/

@[expose] public section
noncomputable section
namespace DCH.Opaque
open PointerMachine HeapFrame
variable {R F : Type} [Fintype R] [Fintype F] [DecidableEq R] [DecidableEq F]
  {p : Phys R F} {s : Mem R F} {e : Names} {r : R} {a : ℕ}

def detach (r : R) : Code R F :=
  .seq (.copy (.val r) (.tmp 4)) (.seq (unlink true) decrement)

def retireFields (r : R) : List F → Code R F
  | [] => detach r
  | f :: fs => .seq (clearField r f) (retireFields r fs)

def retire (r : R) : Code R F := retireFields r Finset.univ.toList

theorem Rep.detach (h : Rep s e p) (ptr : s.reg r = .ptr a)
    (rd : s.heap.lookup a = some (fun _ => .nil)) :
    (detach r).WP p (fun q => Rep {s with heap := s.heap.erase a} e q) := by
  rw [Opaque.detach,Block.WP,Block.WP,h.contents.val,ptr]
  let t := p.put (.tmp 4) (.ptr (e a))
  have rep : Rep s e t := h.tmp (by decide) _
  have live : a ∈ s.heap.keys := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)
  have heap : InHeap s.heap.keys e t := fun i hi => rep.book.heap i (live_sub s hi)
  have addr : t.reg (.tmp 4) = .ptr (e a) := by simp [t,Mem.put]
  apply (rep.book.live.unlink heap live addr).mono
  rintro u ⟨linked,same⟩
  have info : Pending {s with heap := s.heap.erase a} (support s) (refs s) e u := by
    refine ⟨⟨same.keys.trans rep.book.keys,rep.book.all.unchanged same (by decide),?_,?_,?_⟩,
      (rep.contents.unchanged same).erase rd⟩
    · rw [Finmap.keys_erase]; exact linked
    · intro i hi
      rw [same.fields,rep.book.id i hi] <;> simp [prev,next]
    · intro i hi
      rw [same.fields,rep.book.count i hi] <;> simp [prev,next]
  have tag : u.reg (.tmp 4) = shadow e (.ptr a) := by
    rw [same.regs,addr] <;> simp [first,last,shadow]
  exact (info.decrement tag (fun _ => mem_support) (refs_erase (s := s) rd)).mono
    (fun _ ok => ok.1)

omit [Fintype R] [Fintype F] [DecidableEq R] [DecidableEq F] in
private theorem erase_insert_self (s : Mem R F) (a : ℕ) (row : F → Word) :
    (s.heap.insert a row).erase a = s.heap.erase a := by
  apply Finmap.ext_lookup
  intro b
  by_cases eq : b = a
  · subst b; simp
  · simp [Finmap.lookup_erase_ne eq, Finmap.lookup_insert_of_ne _ eq]

theorem Rep.retireFields (h : Rep s e p) (ptr : s.reg r = .ptr a) {row}
    (rd : s.heap.lookup a = some row) (fs : List F) (done : ∀ f, f ∉ fs → row f = .nil) :
    (retireFields r fs).WP p (fun q => Rep {s with heap := s.heap.erase a} e q) := by
  induction fs generalizing s p row with
  | nil =>
    have eq : row = fun _ => .nil := funext fun f => done f (by simp)
    subst row
    exact h.detach ptr rd
  | cons f fs ih =>
    apply (h.clearField ptr rd f).mono
    intro u hu
    have finish (j : F) (hj : j ∉ fs) : Function.update row f Word.nil j = .nil := by
      by_cases eq : j = f
      · subst j; simp
      rw [Function.update_of_ne eq,done j (by simp [eq,hj])]
    simpa only [erase_insert_self s a] using ih hu ptr (Finmap.lookup_insert _) finish

theorem Rep.retire (h : Rep s e p) (ptr : s.reg r = .ptr a) (live : a ∈ s.heap.keys) :
    (retire r).WP p (fun q => Rep {s with heap := s.heap.erase a} e q) := by
  obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp live)
  exact h.retireFields ptr rd _ (by simp)

end DCH.Opaque
