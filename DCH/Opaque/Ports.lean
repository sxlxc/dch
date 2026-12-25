module

public import DCH.Opaque.Interface
public import DCH.Opaque.Assign

/-! The physical input and output registers are separate from the simulated
registers. Changing the input therefore leaves the counts intact until the
entry code replaces the corresponding virtual words. -/

@[expose] public section
noncomputable section
namespace DCH.Opaque
open PointerMachine HeapFrame

def mem (P : HullProgram) (s : P.machine.State) :
    Mem (Fin P.machine.registers) (Fin P.machine.fields) := ⟨s.reg, s.heap⟩

def relation (P : HullProgram) (s : P.machine.State) (p : Memory P) :=
  ∃ e, Rep (mem P s) e p

theorem relation.init (P : HullProgram) : relation P P.empty ⟨fun _ => .nil, ∅⟩ := by
  have emp : support (mem P P.empty) = ∅ := by
    ext i; simp [mem, HullProgram.empty]
  refine ⟨Function.Embedding.refl ℕ, ⟨?_, ?_⟩⟩
  · rw [emp, show (mem P P.empty).heap.keys = ∅ by simp [mem, HullProgram.empty]]
    exact ⟨by simp, Links.empty rfl rfl, Links.empty rfl rfl, by simp, by simp⟩
  · rw [emp]
    exact ⟨fun _ => rfl, fun _ => rfl, by simp, by simp⟩

variable {P : HullProgram} {s : P.machine.State} {p : Memory P}

theorem relation.bound (h : relation P s p) :
    p.heap.keys.card ≤ P.machine.registers + (P.machine.fields + 1) * s.heap.keys.card := by
  obtain ⟨e, hr⟩ := h
  rw [hr.book.keys, Finset.card_image_of_injective _ e.injective]
  simpa only [Fintype.card_fin, mem] using card_support (mem P s)

theorem Rep.io {R F : Type} [Fintype R] [Fintype F] [DecidableEq R] {m : Mem R F}
    {e : Names} {u : Phys R F} (h : Rep m e u) (i : Fin 9) (v : Word) :
    Rep m e (u.put (.io i) v) := by
  constructor
  · apply h.book.keep (q := u.put (.io i) v) rfl _ (fun _ _ => rfl)
    intro j _
    simp [Mem.put]
  · apply h.contents.keep (q := u.put (.io i) v) (Finset.Subset.refl _) _ _
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) <;> intro d <;> simp [Mem.put]

def copyOut (P : HullProgram) : List (Fin 9) → Body P
  | [] => .skip
  | i :: is => .seq (.copy (.val (P.port i)) (.io i)) (copyOut P is)

def leave (P : HullProgram) : Body P := copyOut P (List.finRange 9)

private theorem copyOut_wp {e : Names} (h : Rep (mem P s) e p) (is : List (Fin 9)) :
    (copyOut P is).WP p (fun q => Rep (mem P s) e q ∧ ∀ i,
      q.reg (.io i) = if i ∈ is then word e (s.reg (P.port i)) else p.reg (.io i)) := by
  induction is generalizing p with
  | nil => exact ⟨h, fun i => by simp⟩
  | cons i is ih =>
    rw [copyOut, Block.WP, Block.WP, h.contents.val]
    apply (ih (h.io i _)).mono
    rintro q ⟨rep, regs⟩
    refine ⟨rep, fun j => ?_⟩
    rw [regs]
    by_cases eq : j = i
    · subst j; simp [Mem.put, mem]
    · simp [Mem.put, eq, Function.update_of_ne]

theorem relation.leave (h : relation P s p) :
    (Opaque.leave P).WP p (fun q => relation P s q ∧
      ∀ i x, s.reg (P.port i) = .scalar x → q.reg (.io i) = .scalar x) := by
  obtain ⟨e, rep⟩ := h
  apply (copyOut_wp rep (List.finRange 9)).mono
  rintro q ⟨next, regs⟩
  refine ⟨⟨e, next⟩, fun i x hx => ?_⟩
  simp [regs, hx, word]

def receive (P : HullProgram) (i : Fin 9) : Body P :=
  .seq (.copy (.io i) (.tmp 13)) (.seq (.clear (.tmp 14)) (assign (P.port i)))

def enter (P : HullProgram) : Body P :=
  .seq (receive P 0) (.seq (receive P 1) (receive P 2))

private theorem receive_wp {e : Names} {m : Mem (Fin P.machine.registers) (Fin P.machine.fields)}
    (h : Rep m e p) {i : Fin 9} {x : ℝ} (arg : p.reg (.io i) = .scalar x) :
    (receive P i).WP p (fun q => Rep (m.put (P.port i) (.scalar x)) e q ∧ IOEq p q) := by
  rw [receive, Block.WP, Block.WP, arg, Block.WP, Block.WP]
  let u := (p.put (.tmp 13) (.scalar x)).put (.tmp 14) .nil
  have hu : Rep m e u := (h.tmp (i := 13) (by decide) _).tmp (by decide) _
  apply (hu.assign (w := .scalar x) (by simp [u, Mem.put, word]) (by simp [u, Mem.put, shadow])
    (by simp) (P.port i)).mono
  rintro q ⟨next, io⟩
  exact ⟨next, fun j => (io j).trans (by simp [u, Mem.put])⟩

theorem relation.enter (h : relation P s p) (op : HullOp) :
    (Opaque.enter P).WP (supply P p op) (fun q => relation P (P.start s op) q) := by
  obtain ⟨e, rep⟩ := h
  have start : Rep (mem P s) e (supply P p op) := ((rep.io 0 _).io 1 _).io 2 _
  have arg0 : (supply P p op).reg (.io 0) = .scalar (HullProgram.input op).1 := by
    simp [supply, Mem.put]
  have arg1 : (supply P p op).reg (.io 1) = .scalar (HullProgram.input op).2.1 := by
    simp [supply, Mem.put]
  have arg2 : (supply P p op).reg (.io 2) = .scalar (HullProgram.input op).2.2 := by
    simp [supply, Mem.put]
  rw [Opaque.enter, Block.WP]
  apply (receive_wp (P := P) start arg0).mono
  rintro q ⟨hq, ioq⟩
  rw [Block.WP]
  apply (receive_wp (P := P) hq ((ioq 1).trans arg1)).mono
  rintro t ⟨ht, iot⟩
  apply (receive_wp (P := P) ht (((ioq.trans iot) 2).trans arg2)).mono
  exact fun _ hu => ⟨e, hu.1⟩

end DCH.Opaque
