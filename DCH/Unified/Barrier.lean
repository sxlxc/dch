module

public import DCH.Machine.RecordCall
public import DCH.Machine.RegisterBank
public import DCH.Machine.Protected
public import DCH.Machine.ArenaCall
public import DCH.Machine.ClearRegisters
public import DCH.Hull.ChartIndex
import Mathlib.Tactic

/-! Barrier-guarded field widening for arbitrary allocating and releasing routines.
Allocates one temporary high-address barrier row so `State.fresh` stays strictly
above all pre-existing addresses during the widened subcall, then releases the
barrier row. Preserves all extra fields of surviving rows without suppressing
hardware `.release`. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Barrier
open PointerMachine HeapFrame RecordFields Protection FingerTree.Code.Flow
open scoped Classical

def projectRow (K : ℕ) (r : Fin (F + K) → Word) : Fin F → Word :=
  fun i => r (Fin.castAdd K i)

def extraRow (K : ℕ) (r : Fin (F + K) → Word) : Fin K → Word :=
  fun i => r (Fin.natAdd F i)

theorem extend_split (K : ℕ) (r : Fin (F + K) → Word) :
    RecordFields.extend (projectRow K r) (extraRow K r) = r := by
  funext i
  exact Fin.addCases (fun j => RecordFields.first ..) (fun j => RecordFields.last ..) i

def projectN (K : ℕ) (h : Rows (F + K)) : Rows F :=
  Finmap.keysLookupEquiv.symm
    ⟨⟨h.keys, fun i => (h.lookup i).map (projectRow K)⟩,
      fun i => by simp [Finmap.lookup_isSome, Finmap.mem_keys]⟩

def extraN (K : ℕ) (h : Rows (F + K)) : Extra K :=
  fun i => match h.lookup i with
    | some r => extraRow K r
    | none => fun _ => .nil

@[simp] theorem projectN_keys (K : ℕ) (h : Rows (F + K)) : (projectN K h).keys = h.keys := by
  simp [projectN]

@[simp] theorem projectN_lookup (K : ℕ) (h : Rows (F + K)) (i : ℕ) :
    (projectN K h).lookup i = (h.lookup i).map (projectRow K) := by
  simp [projectN]

theorem heap_projectN (K : ℕ) (h : Rows (F + K)) :
    RecordFields.heap (extraN K h) (projectN K h) = h := by
  apply Finmap.ext_lookup
  intro i
  rw [RecordFields.lookup, projectN_lookup]
  cases rd : h.lookup i with
  | none => rfl
  | some r =>
    simp only [Option.map_some, extraN, rd, extend_split]

theorem projectN_heap (e : Extra K) (h : Rows F) :
    projectN K (RecordFields.heap e h) = h := by
  apply Finmap.ext_lookup
  intro i
  rw [projectN_lookup, RecordFields.lookup]
  cases rd : h.lookup i with
  | none => rfl
  | some r =>
    simp only [Option.map_some]
    congr 1
    funext j
    simp [projectRow]

theorem extraN_outside (K : ℕ) (h : Rows (F + K)) {i : ℕ} (hi : i ∉ h.keys) :
    extraN K h i = fun _ => .nil := by
  have none_ : h.lookup i = none := Finmap.lookup_eq_none.mpr (by simpa [Finmap.mem_keys] using hi)
  simp [extraN, none_]

theorem extraN_heap (e : Extra K) (h : Rows F) {i : ℕ} (hi : i ∈ h.keys) :
    extraN K (RecordFields.heap e h) i = e i := by
  obtain ⟨r, rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hi)
  simp only [extraN, RecordFields.lookup, rd, Option.map_some]
  funext j
  simp [extraRow]

theorem projectN_union (K : ℕ) (h₁ h₂ : Rows (F + K)) :
    projectN K (h₁ ∪ h₂) = projectN K h₁ ∪ projectN K h₂ := by
  apply Finmap.ext_lookup
  intro i
  by_cases hi : i ∈ h₁
  · have hi' : i ∈ projectN K h₁ := by
      rw [← Finmap.mem_keys, projectN_keys]; exact Finmap.mem_keys.mpr hi
    rw [projectN_lookup, Finmap.lookup_union_left hi, Finmap.lookup_union_left hi', projectN_lookup]
  · have hi' : i ∉ projectN K h₁ := by
      rw [← Finmap.mem_keys, projectN_keys]; exact fun m => hi (Finmap.mem_keys.mp m)
    rw [projectN_lookup, Finmap.lookup_union_right hi, Finmap.lookup_union_right hi', projectN_lookup]

theorem projectN_disjoint (K : ℕ) {h₁ h₂ : Rows (F + K)} (dis : h₁.Disjoint h₂) :
    (projectN K h₁).Disjoint (projectN K h₂) := by
  intro i hi₁ hi₂
  have h1 : i ∈ h₁ := Finmap.mem_keys.mp (projectN_keys K h₁ ▸ Finmap.mem_keys.mpr hi₁)
  have h2 : i ∈ h₂ := Finmap.mem_keys.mp (projectN_keys K h₂ ▸ Finmap.mem_keys.mpr hi₂)
  exact dis i h1 h2

/-- Allocate one blank row at `State.fresh` into register `d`. -/
def allocReg (d : Fin R) : Routine R F :=
  ⟨2, 0, fun i => if i = 0 then .alloc d 1 else .halt⟩

theorem allocReg_runs (s : Store R F) (d : Fin R) :
    let g := s.heap.keys.sup Nat.succ
    (allocReg d).Runs s ⟨Function.update s.reg d (.ptr g), s.heap.insert g (fun _ => .nil)⟩
      1 (s.size + 1) := by
  dsimp only
  let g := s.heap.keys.sup Nat.succ
  have free : g ∉ s.heap.keys := fun hi => Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) hi)
  have one : (s.heap.insert g (fun _ => Word.nil)).keys = insert g s.heap.keys := by
    ext; simp [Finmap.mem_keys]
  refine ⟨(1 : Fin 2), rfl, ?_⟩
  have step1 : (allocReg d).machine.step ((allocReg d).state (allocReg d).first s) =
      some ((allocReg d).state (1 : Fin 2)
        ⟨Function.update s.reg d (.ptr g), s.heap.insert g (fun _ => .nil)⟩) := rfl
  exact (Trace.step step1 (.refl _)).weaken le_rfl (by
    change max s.heap.keys.card (s.heap.insert g _).keys.card ≤ s.heap.keys.card + 1
    rw [one, Finset.card_insert_of_notMem free]; omega)

/-- Release the live row pointed to by register `d`. -/
def freeReg (d : Fin R) : Routine R F :=
  ⟨2, 0, fun i => if i = 0 then .release d 1 else .halt⟩

theorem freeReg_runs (s : Store R F) (d : Fin R) {g : ℕ} (ptr : s.reg d = .ptr g) (live : g ∈ s.heap) :
    (freeReg d).Runs s ⟨s.reg, s.heap.erase g⟩ 1 s.size := by
  have step1 : (freeReg d).machine.step ((freeReg d).state (freeReg d).first s) =
      some ((freeReg d).state (1 : Fin 2) ⟨s.reg, s.heap.erase g⟩) := by
    simp [freeReg, Routine.machine, Routine.state, PointerMachine.step, ptr, live]
  have cap : (s.heap.erase g).keys.card ≤ s.size := by
    rw [Finmap.keys_erase]; exact Finset.card_erase_le
  exact ⟨(1 : Fin 2), rfl, (Trace.step step1 (.refl _)).weaken le_rfl (max_le le_rfl cap)⟩

/-- Core guarded lifting lemma for arbitrary `K` extra fields.
If a protected row `g ∈ D` stays live throughout `P` and `e` is blank above `g`,
then `RecordFields.routine P K` keeps `e` completely unchanged across all `.alloc`
and `.release` steps. -/
theorem guarded_lift (P : Routine R F) (K : ℕ) {s t : Store R F} {k p g : ℕ} {D : Finset ℕ}
    (run : P.Runs s t k p) (e : Extra K) (blank : ∀ i, g < i → e i = fun _ => .nil)
    (bound : g ∈ D) (ok : Guard D s) :
    (RecordFields.routine P K).Runs (RecordFields.store e s) (RecordFields.store e t) k p ∧
    Guard D t := by
  have lift {a b : P.machine.State} {n c} (path : Trace P.machine a b n c)
      (safe : Guard D (data a)) :
      Trace (RecordFields.machine P.machine K) (RecordFields.state e a) (RecordFields.state e b) n c ∧
      Guard D (data b) := by
    induction path with
    | refl a =>
      exact ⟨(Trace.refl (RecordFields.state e a)).weaken le_rfl
        (by change (RecordFields.heap e a.heap).keys.card ≤ _; rw [RecordFields.keys]), safe⟩
    | @step a b u n c taken _ ih =>
      have gt : g < a.fresh := Finset.le_sup (f := Nat.succ) (safe.live bound)
      have eq : stepExtra a e = e := by
        unfold stepExtra
        split <;> simp [RecordFields.cleared, ← blank _ gt, Function.update_eq_self]
      have ev := RecordFields.step e taken
      rw [eq] at ev
      obtain ⟨rest, endSafe⟩ := ih (Protection.step safe taken).1
      exact ⟨(Trace.step ev rest).weaken le_rfl
        (by change max (RecordFields.heap e a.heap).keys.card c ≤ _; rw [RecordFields.keys]), endSafe⟩
    | weaken _ ht hp ih =>
      obtain ⟨tr, endSafe⟩ := ih safe
      exact ⟨tr.weaken ht hp, endSafe⟩
  obtain ⟨j, halt, path⟩ := run
  obtain ⟨tr, endSafe⟩ := lift path ok
  exact ⟨⟨j, by simp [RecordFields.routine, halt, RecordFields.fields], tr⟩, endSafe⟩

/-- Barrier-guarded widening of ANY routine `P : Routine R F` (supporting arbitrary
`.alloc` and `.release`) to `F + K` fields using 1 extra register `Fin.last R`. -/
def widen (P : Routine R F) (K : ℕ) : Routine (R + 1) (F + K) :=
  let gReg : Fin (R + 1) := Fin.last R
  .seq gReg (allocReg gReg) (.seq gReg ((RecordFields.routine P K).bank 1) (freeReg gReg))

/-- Every pointer in `s.reg` (on the `Fin R` prefix) and `projectN K s.heap` avoids `g`. -/
def SafeBarrier (s : Store (R + 1) (F + K)) : Prop :=
  let g := s.heap.keys.sup Nat.succ
  (∀ r : Fin R, s.reg (Fin.castAdd 1 r) ≠ .ptr g) ∧
  (∀ i row, s.heap.lookup i = some row → ∀ f : Fin F, row (Fin.castAdd K f) ≠ .ptr g)

/-- Automatic `SafeBarrier` whenever all pointers in the `Fin R` registers and
first `F` fields refer to live addresses in `s.heap`. -/
theorem safeBarrier_of_live {s : Store (R + 1) (F + K)}
    (regs : ∀ (r : Fin R) (a : ℕ), s.reg (Fin.castAdd 1 r) = .ptr a → a ∈ s.heap.keys)
    (rows : ∀ i row, s.heap.lookup i = some row →
      ∀ (f : Fin F) (a : ℕ), row (Fin.castAdd K f) = .ptr a → a ∈ s.heap.keys) :
    SafeBarrier s := by
  let g := s.heap.keys.sup Nat.succ
  have fresh : g ∉ s.heap.keys := fun hi => Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) hi)
  exact ⟨fun r eq => fresh (regs r g eq), fun i row rd f eq => fresh (rows i row rd f g eq)⟩

private theorem castAdd_ne_last (r : Fin R) : Fin.castAdd 1 r ≠ Fin.last R := by
  intro eq
  have := congrArg Fin.val eq
  simp at this
  omega

/-- Execute `widen P K` on any `Store (R+1) (F+K)` satisfying `SafeBarrier`.
Every surviving pre-existing row keeps its exact extra fields `F..F+K-1`, every
released row is hardware-released, and peak space is `max (s.size + 1) p` (just `p`
whenever `P` runs on the barrier-augmented store of size `s.size + 1`). -/
theorem widen_runs (P : Routine R F) (K : ℕ) (s : Store (R + 1) (F + K))
    (safe : SafeBarrier s) {t : Store R F} {k p : ℕ}
    (run : P.Runs ⟨s.base.reg, (projectN K s.heap).insert (s.heap.keys.sup Nat.succ) (fun _ => .nil)⟩
      t k p) :
    let g := s.heap.keys.sup Nat.succ
    let outHeap : Rows (F + K) := (RecordFields.heap (extraN K s.heap) t.heap).erase g
    let outReg : Fin (R + 1) → Word :=
      (Store.extend (R := R) (K := 1) (F := F + K) ⟨t.reg, outHeap⟩ (fun _ => .ptr g)).reg
    (widen P K).Runs s ⟨outReg, outHeap⟩ (k + 4) (max (s.size + 1) p) ∧
    g ∈ t.heap.keys ∧
    projectN K outHeap = t.heap.erase g ∧
    (∀ i ∈ t.heap.keys, i ≠ g →
      outHeap.lookup i = (t.heap.lookup i).map (fun r => RecordFields.extend r (extraN K s.heap i))) ∧
    (∀ i ∈ s.heap.keys, t.heap.lookup i = (projectN K s.heap).lookup i →
      outHeap.lookup i = s.heap.lookup i) := by
  let g := s.heap.keys.sup Nat.succ
  let gReg : Fin (R + 1) := Fin.last R
  have fresh : g ∉ s.heap.keys := fun hi => Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) hi)
  have freshP : g ∉ (projectN K s.heap).keys := by simpa using fresh
  -- Step 1: allocate barrier row `g`
  let m : Store (R + 1) (F + K) :=
    ⟨Function.update s.reg gReg (.ptr g), s.heap.insert g (fun _ => .nil)⟩
  have step1 : (allocReg gReg).Runs s m 1 (s.size + 1) := allocReg_runs s gReg
  -- Build Guard {g} on the projected base store
  let base : Store R F := ⟨s.base.reg, (projectN K s.heap).insert g (fun _ => .nil)⟩
  have guardG : Guard {g} base := by
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      rw [Finset.mem_singleton.mp ha]
      exact Finmap.mem_keys.mpr (Finmap.mem_insert.mpr (.inl rfl))
    · intro r a ha
      rw [Finset.mem_singleton.mp ha]
      exact safe.1 r
    · intro i row hi rd f a ha
      rw [Finset.mem_singleton.mp ha]
      have ne : i ≠ g := fun eq => hi (Finset.mem_singleton.mpr eq)
      rw [Finmap.lookup_insert_of_ne _ ne, projectN_lookup] at rd
      obtain ⟨r, rrd, rfl⟩ := Option.map_eq_some_iff.mp rd
      exact safe.2 i r rrd f
  have blank : ∀ i, g < i → extraN K s.heap i = fun _ => .nil := by
    intro i hi
    apply extraN_outside K s.heap
    intro mem
    exact (not_le.mpr hi) (Nat.le_of_lt (Finset.le_sup (f := Nat.succ) mem))
  -- Step 2: guarded lift of P
  obtain ⟨lifted0, endGuard⟩ := guarded_lift P K run (extraN K s.heap) blank
    (Finset.mem_singleton_self g) guardG
  have mHeap : RecordFields.heap (extraN K s.heap) base.heap = m.heap := by
    have eq1 : RecordFields.cleared (extraN K s.heap) g = extraN K s.heap := by
      unfold RecordFields.cleared
      rw [← extraN_outside K s.heap fresh, Function.update_eq_self]
    change RecordFields.heap (extraN K s.heap) ((projectN K s.heap).insert g (fun _ => .nil)) =
      s.heap.insert g (fun _ => .nil)
    rw [← eq1, RecordFields.allocate (extraN K s.heap) (projectN K s.heap) g freshP,
      heap_projectN K s.heap]
  have mBase : m.base (K := 1) = RecordFields.store (extraN K s.heap) base := by
    refine Store.mk.injEq .. |>.mpr ⟨?_, mHeap.symm⟩
    funext r
    change Function.update s.reg gReg (.ptr g) (Fin.castAdd 1 r) = s.reg (Fin.castAdd 1 r)
    exact Function.update_of_ne (castAdd_ne_last r) ..
  have mExtra : m.extra (K := 1) = fun _ => .ptr g := by
    funext i
    fin_cases i
    change Function.update s.reg gReg (.ptr g) (Fin.natAdd R 0) = .ptr g
    have hlast : Fin.natAdd R (0 : Fin 1) = gReg := by ext; simp [gReg]
    rw [hlast, Function.update_self]
  have step2 := Routine.bank_runs (RecordFields.routine P K) (fun _ : Fin 1 => Word.ptr g) lifted0
  have eqStart : (RecordFields.store (extraN K s.heap) base).extend (fun _ : Fin 1 => Word.ptr g) = m := by
    rw [← mBase, ← mExtra, Store.extend_base]
  rw [eqStart] at step2
  -- Step 3: release barrier row `g`
  let mid := (RecordFields.store (extraN K s.heap) t).extend (fun _ : Fin 1 => Word.ptr g)
  have gLiveT : g ∈ t.heap.keys := endGuard.live (Finset.mem_singleton_self g)
  have gLiveMid : g ∈ mid.heap := by
    change g ∈ RecordFields.heap (extraN K s.heap) t.heap
    rw [← Finmap.mem_keys, RecordFields.keys]
    exact gLiveT
  have midPtr : mid.reg gReg = .ptr g := by
    have hlast : gReg = Fin.natAdd R (0 : Fin 1) := by ext; simp [gReg]
    rw [hlast]; simp [mid, Store.extend]
  have step3 : (freeReg gReg).Runs mid ⟨mid.reg, mid.heap.erase g⟩ 1 mid.size :=
    freeReg_runs mid gReg midPtr gLiveMid
  have midCap : mid.size ≤ p := step2.output_size
  have whole := Routine.seq_runs gReg step1 (Routine.seq_runs gReg step2 step3)
  refine ⟨whole.mono (by omega) (by omega), gLiveT, ?_, ?_, ?_⟩
  · change projectN K ((RecordFields.heap (extraN K s.heap) t.heap).erase g) = t.heap.erase g
    rw [← RecordFields.erase (extraN K s.heap) t.heap g, projectN_heap]
  · intro i _ ne
    change ((RecordFields.heap (extraN K s.heap) t.heap).erase g).lookup i = _
    rw [Finmap.lookup_erase_ne ne, RecordFields.lookup]
  · intro i hi eq
    have ne : i ≠ g := fun h => fresh (h ▸ hi)
    change ((RecordFields.heap (extraN K s.heap) t.heap).erase g).lookup i = s.heap.lookup i
    rw [Finmap.lookup_erase_ne ne, RecordFields.lookup, eq, ← RecordFields.lookup, heap_projectN]

/-- Framed barrier-guarded widening against an **arbitrary** caller `frame` with
ZERO assumptions on the contents of `frame`. Only requires that `s.reg` (on `Fin R`)
and `owned` contain no pointers into `frame` and no pointer to `g = s.heap.keys.sup Nat.succ`
(e.g., all pointers in `s.base.reg` and `owned` point into `owned`). -/
theorem widen_framed (P : Routine R F) (K : ℕ) (s : Store (R + 1) (F + K))
    {owned frame : Rows (F + K)} (hheap : s.heap = owned ∪ frame) (hdis : owned.Disjoint frame)
    (hregs : ∀ r : Fin R, ∀ a, s.reg (Fin.castAdd 1 r) = .ptr a → a ∈ owned.keys)
    (hown : ∀ i row, owned.lookup i = some row →
      ∀ f : Fin F, ∀ a, row (Fin.castAdd K f) = .ptr a → a ∈ owned.keys)
    {t : Store R F} {k p : ℕ}
    (run : P.Runs ⟨s.base.reg, (projectN K s.heap).insert (s.heap.keys.sup Nat.succ) (fun _ => .nil)⟩
      t k p) :
    let g := s.heap.keys.sup Nat.succ
    let outHeap : Rows (F + K) := (RecordFields.heap (extraN K s.heap) t.heap).erase g
    let outReg : Fin (R + 1) → Word :=
      (Store.extend (R := R) (K := 1) (F := F + K) ⟨t.reg, outHeap⟩ (fun _ => .ptr g)).reg
    (widen P K).Runs s ⟨outReg, outHeap⟩ (k + 4) (max (s.size + 1) p) ∧
    g ∈ t.heap.keys ∧
    projectN K outHeap = t.heap.erase g ∧
    (∀ i ∈ frame.keys, outHeap.lookup i = frame.lookup i) ∧
    (∀ i ∈ t.heap.keys, i ≠ g →
      outHeap.lookup i = (t.heap.lookup i).map (fun r => RecordFields.extend r (extraN K s.heap i))) := by
  let g := s.heap.keys.sup Nat.succ
  let gReg : Fin (R + 1) := Fin.last R
  let D : Finset ℕ := insert g frame.keys
  have fresh : g ∉ s.heap.keys := fun hi => Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) hi)
  have freshP : g ∉ (projectN K s.heap).keys := by simpa using fresh
  have disOwnD : ∀ a ∈ owned.keys, a ∉ D := by
    intro a ha hD
    rcases Finset.mem_insert.mp hD with rfl | hF
    · exact fresh (by rw [hheap, Finmap.keys_union]; exact Finset.mem_union_left _ ha)
    · exact hdis a (Finmap.mem_keys.mp ha) (Finmap.mem_keys.mp hF)
  let m : Store (R + 1) (F + K) :=
    ⟨Function.update s.reg gReg (.ptr g), s.heap.insert g (fun _ => .nil)⟩
  have step1 : (allocReg gReg).Runs s m 1 (s.size + 1) := allocReg_runs s gReg
  let base : Store R F := ⟨s.base.reg, (projectN K s.heap).insert g (fun _ => .nil)⟩
  have guardD : Guard D base := by
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | hF
      · exact Finmap.mem_keys.mpr (Finmap.mem_insert.mpr (.inl rfl))
      · refine Finmap.mem_keys.mpr (Finmap.mem_insert.mpr (.inr ?_))
        rw [← Finmap.mem_keys, projectN_keys, hheap, Finmap.keys_union]
        exact Finset.mem_union_right _ hF
    · intro r a ha eq
      exact disOwnD a (hregs r a eq) ha
    · intro i row hi rd f a ha eq
      have neG : i ≠ g := fun h => by subst h; exact hi (Finset.mem_insert_self g _)
      have nF : i ∉ frame.keys := fun h => hi (Finset.mem_insert_of_mem h)
      rw [Finmap.lookup_insert_of_ne _ neG, projectN_lookup] at rd
      obtain ⟨rFull, rrd, rfl⟩ := Option.map_eq_some_iff.mp rd
      have hmemS : i ∈ s.heap.keys := Finmap.mem_of_lookup_eq_some rrd
      have hmemO : i ∈ owned := by
        rw [hheap, Finmap.keys_union] at hmemS
        exact Finmap.mem_keys.mp ((Finset.mem_union.mp hmemS).resolve_right nF)
      have rrdO : owned.lookup i = some rFull := by
        rw [hheap, Finmap.lookup_union_left hmemO] at rrd; exact rrd
      exact disOwnD a (hown i rFull rrdO f a eq) ha
  have blank : ∀ i, g < i → extraN K s.heap i = fun _ => .nil := by
    intro i hi
    apply extraN_outside K s.heap
    intro mem
    exact (not_le.mpr hi) (Nat.le_of_lt (Finset.le_sup (f := Nat.succ) mem))
  obtain ⟨lifted0, endGuard⟩ := guarded_lift P K run (extraN K s.heap) blank
    (Finset.mem_insert_self g _) guardD
  have hSameD : Protection.Same D base t := by
    -- Extract Same from Trace via Protection.step
    obtain ⟨j, _, path⟩ := run
    have aux : ∀ {a b : P.machine.State} {n c}, Trace P.machine a b n c →
        Guard D (data a) → Protection.Same D (data a) (data b) := by
      intro a b n c tr
      induction tr with
      | refl _ => intro _; exact fun _ _ => rfl
      | @step a b u _ _ st _ ih =>
        intro ok
        obtain ⟨ok', same1⟩ := Protection.step ok st
        have same2 := ih ok'
        exact fun i hi => (same2 i hi).trans (same1 i hi)
      | weaken _ _ _ ih => exact ih
    exact aux path guardD
  have mHeap : RecordFields.heap (extraN K s.heap) base.heap = m.heap := by
    have eq1 : RecordFields.cleared (extraN K s.heap) g = extraN K s.heap := by
      unfold RecordFields.cleared
      rw [← extraN_outside K s.heap fresh, Function.update_eq_self]
    change RecordFields.heap (extraN K s.heap) ((projectN K s.heap).insert g (fun _ => .nil)) =
      s.heap.insert g (fun _ => .nil)
    rw [← eq1, RecordFields.allocate (extraN K s.heap) (projectN K s.heap) g freshP,
      heap_projectN K s.heap]
  have mBase : m.base (K := 1) = RecordFields.store (extraN K s.heap) base := by
    refine Store.mk.injEq .. |>.mpr ⟨?_, mHeap.symm⟩
    funext r
    change Function.update s.reg gReg (.ptr g) (Fin.castAdd 1 r) = s.reg (Fin.castAdd 1 r)
    exact Function.update_of_ne (castAdd_ne_last r) ..
  have mExtra : m.extra (K := 1) = fun _ => .ptr g := by
    funext i; fin_cases i
    change Function.update s.reg gReg (.ptr g) (Fin.natAdd R 0) = .ptr g
    have hlast : Fin.natAdd R (0 : Fin 1) = gReg := by ext; simp [gReg]
    rw [hlast, Function.update_self]
  have step2 := Routine.bank_runs (RecordFields.routine P K) (fun _ : Fin 1 => Word.ptr g) lifted0
  have eqStart : (RecordFields.store (extraN K s.heap) base).extend (fun _ : Fin 1 => Word.ptr g) = m := by
    rw [← mBase, ← mExtra, Store.extend_base]
  rw [eqStart] at step2
  let mid := (RecordFields.store (extraN K s.heap) t).extend (fun _ : Fin 1 => Word.ptr g)
  have gLiveT : g ∈ t.heap.keys := endGuard.live (Finset.mem_insert_self g _)
  have gLiveMid : g ∈ mid.heap := by
    change g ∈ RecordFields.heap (extraN K s.heap) t.heap
    rw [← Finmap.mem_keys, RecordFields.keys]; exact gLiveT
  have midPtr : mid.reg gReg = .ptr g := by
    have hlast : gReg = Fin.natAdd R (0 : Fin 1) := by ext; simp [gReg]
    rw [hlast]; simp [mid, Store.extend]
  have step3 : (freeReg gReg).Runs mid ⟨mid.reg, mid.heap.erase g⟩ 1 mid.size :=
    freeReg_runs mid gReg midPtr gLiveMid
  have midCap : mid.size ≤ p := step2.output_size
  have whole := Routine.seq_runs gReg step1 (Routine.seq_runs gReg step2 step3)
  refine ⟨whole.mono (by omega) (by omega), gLiveT, ?_, ?_, ?_⟩
  · change projectN K ((RecordFields.heap (extraN K s.heap) t.heap).erase g) = t.heap.erase g
    rw [← RecordFields.erase (extraN K s.heap) t.heap g, projectN_heap]
  · intro i hi
    have hmemS : i ∈ s.heap.keys := by rw [hheap, Finmap.keys_union]; exact Finset.mem_union_right _ hi
    have ne : i ≠ g := fun eq => fresh (eq ▸ hmemS)
    have hEqT : t.heap.lookup i = (projectN K s.heap).lookup i := by
      have s1 := hSameD i (Finset.mem_insert_of_mem hi)
      rw [Finmap.lookup_insert_of_ne _ ne] at s1
      exact s1
    have hNotO : i ∉ owned := fun h => hdis i h (Finmap.mem_keys.mp hi)
    change ((RecordFields.heap (extraN K s.heap) t.heap).erase g).lookup i = frame.lookup i
    rw [Finmap.lookup_erase_ne ne, RecordFields.lookup, hEqT, ← RecordFields.lookup,
      heap_projectN, hheap, Finmap.lookup_union_right hNotO]
  · intro i _ ne
    change ((RecordFields.heap (extraN K s.heap) t.heap).erase g).lookup i = _
    rw [Finmap.lookup_erase_ne ne, RecordFields.lookup]

/-- Widen any 4-field read-only query routine (`ChartIndex.Index`) to `4 + K` fields
(e.g. `K = 8` for `F = 12`) using the same barrier technique plus register clearing. -/
def widenQuery (K : ℕ) {d : ℕ} (P : Routine (3 + d) 4) : Routine ((3 + d) + 1) (4 + K) :=
  let scratch := (List.finRange (3 + d)).filter (fun i => 3 ≤ i.val)
  let r0 : Fin (3 + d) := ⟨0, by omega⟩
  widen (Routine.seq r0 ((ClearRegisters.code scratch).code r0) P) K

end DCH.Unified.Barrier
