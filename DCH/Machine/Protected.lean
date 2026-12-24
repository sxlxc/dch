module

public import DCH.Machine.Routine
import Mathlib.Tactic

/-! Frame addresses cannot be manufactured from scalars. If local rows
and registers have no pointers into a live caller frame, each executed
instruction preserves that frame, including at address reuse. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine.Protection
open scoped Classical

def Avoid (D : Finset ℕ) (w : Word) : Prop := ∀ i∈D,w≠.ptr i
@[simp] theorem nil_avoids (D : Finset ℕ) : Avoid D .nil := by intro i hi;exact Word.noConfusion
@[simp] theorem scalar_avoids (D : Finset ℕ) (v : ℝ) : Avoid D (.scalar v) := by intro i hi;exact Word.noConfusion
@[simp] theorem ptr_avoids (D : Finset ℕ) (i : ℕ) : Avoid D (.ptr i) ↔ i∉D := by
  change (∀j∈D,Word.ptr i≠.ptr j) ↔ _
  simp

def Values (D : Finset ℕ) (v : Fin R→Word) := ∀ i,Avoid D (v i)

theorem Values.put {D : Finset ℕ} {v : Fin R→Word} (safe : Values D v) (d : Fin R) {w : Word} (hw : Avoid D w) :
    Values D (Function.update v d w) := by
  intro i;by_cases eq : i=d
  · subst i;simpa using hw
  · simpa [Function.update_of_ne eq] using safe i

structure Guard (D : Finset ℕ) (s : Store R F) : Prop where
  live : D⊆s.heap.keys
  registers : Values D s.reg
  rows : ∀ {i row},i∉D → s.heap.lookup i=some row → Values D row

def Same (D : Finset ℕ) (s t : Store R F) := ∀i∈D,t.heap.lookup i=s.heap.lookup i

def Preserves (D : Finset ℕ) (s t : Store R F) := Guard D t ∧ Same D s t

theorem Guard.put {D : Finset ℕ} {s : Store R F} (ok : Guard D s) {r : Fin R} {w} (safe : Avoid D w) :
    Preserves D s ⟨Function.update s.reg r w,s.heap⟩ := ⟨⟨ok.live,ok.registers.put r safe,ok.rows⟩,fun _ _ => rfl⟩

theorem Guard.write {D : Finset ℕ} {s : Store R F} (ok : Guard D s) {i : ℕ} {row : Fin F→Word}
    (free : i∉D) (safe : Values D row) :
    Preserves D s ⟨s.reg,s.heap.insert i row⟩ := by
  refine ⟨⟨fun a ha => Finmap.mem_keys.mpr (Finmap.mem_insert.mpr (.inr (Finmap.mem_keys.mp (ok.live ha)))),
    ok.registers,?_⟩,fun a ha => Finmap.lookup_insert_of_ne _ (fun eq => free (eq ▸ ha))⟩
  intro j v miss rd
  by_cases eq : j=i
  · subst j;simp at rd;exact rd ▸ safe
  · exact ok.rows miss ((Finmap.lookup_insert_of_ne _ eq).symm.trans rd)

theorem Guard.allocate {D : Finset ℕ} {s : Store R F} (ok : Guard D s) {i : ℕ} (r : Fin R) (free : i∉s.heap.keys) :
    Preserves D s ⟨Function.update s.reg r (.ptr i),s.heap.insert i (fun _ => .nil)⟩ := by
  have miss : i∉D := fun hi => free (ok.live hi)
  obtain ⟨ins,same⟩ := ok.write (row:=fun _ => .nil) miss (fun _ => nil_avoids _)
  exact ⟨⟨ins.live,ok.registers.put r ((ptr_avoids ..).mpr miss),ins.rows⟩,same⟩

theorem Guard.release {D : Finset ℕ} {s : Store R F} (ok : Guard D s) {i : ℕ} (free : i∉D) :
    Preserves D s ⟨s.reg,s.heap.erase i⟩ := by
  refine ⟨⟨?_,ok.registers,?_⟩,fun a ha => Finmap.lookup_erase_ne (fun eq => free (eq ▸ ha))⟩
  · intro a ha
    simp only [Finmap.keys_erase,Finset.mem_erase]
    exact ⟨fun eq => free (eq ▸ ha),ok.live ha⟩
  · intro j v miss rd
    by_cases eq : j=i
    · subst j;simp at rd
    · exact ok.rows miss ((Finmap.lookup_erase_ne eq).symm.trans rd)

def data {M : PointerMachine} (s : M.State) : Store M.registers M.fields := ⟨s.reg,s.heap⟩

theorem step {M : PointerMachine} {s t : M.State} {D : Finset ℕ} (ok : Guard D (data s))
    (ran : M.step s=some t) : Preserves D (data s) (data t) := by
  cases op : M.code s.pc with
  | halt => simp [PointerMachine.step,op] at ran
  | clear d n | constant _ d n =>
    simp [PointerMachine.step,op] at ran;subst t;apply ok.put;simp
  | copy x d n =>
    simp [PointerMachine.step,op] at ran;subst t;exact ok.put (ok.registers x)
  | equal _ _ _ _ =>
    simp [PointerMachine.step,op] at ran;subst t;exact ⟨ok,fun _ _ => rfl⟩
  | less x y _ _ | arithmetic _ x y _ _ =>
    cases hx : s.reg x <;> cases hy : s.reg y <;> simp [PointerMachine.step,op,hx,hy] at ran
    subst t;first | exact ⟨ok,fun _ _ => rfl⟩ | exact ok.put (scalar_avoids _ _)
  | alloc d n => simp [PointerMachine.step,op] at ran;subst t;exact ok.allocate d (fresh_not_mem s)
  | read p f d n | write p f d n =>
    cases hp : s.reg p <;> simp [PointerMachine.step,op,hp] at ran
    rename_i i
    have safe := ok.registers p
    change Avoid D (s.reg p) at safe
    rw [hp,ptr_avoids] at safe
    cases rd : s.heap.lookup i <;> simp [rd] at ran
    subst t
    first | exact ok.put (ok.rows safe rd f) | exact ok.write safe ((ok.rows safe rd).put f (ok.registers d))
  | release p n =>
    cases hp : s.reg p <;> simp [PointerMachine.step,op,hp] at ran
    rename_i i
    by_cases live : i∈s.heap <;> simp [guard,live] at ran
    subst t
    have safe := ok.registers p
    change Avoid D (s.reg p) at safe
    exact ok.release ((ptr_avoids ..).mp (hp ▸ safe))

end DCH.PointerMachine.Protection
