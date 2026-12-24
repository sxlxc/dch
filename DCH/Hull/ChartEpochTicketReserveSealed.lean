module

public import DCH.Hull.ChartEpochTicketReserveGrowing
import Mathlib.Tactic

/-! Every pointer in the private part of a chart still names a resident cell
after a translated edit. The caller can then replace its own rows arbitrarily. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine.Reserve
open HeapFrame Protection FingerTree.Code.Flow RecordFields
open scoped Classical
variable {D : Finset ℕ} {R F : ℕ} {s t : Store R F}

def Inside (S : Finset ℕ) (w : Word) : Prop := ∀i,w=.ptr i → i∈S
def Within (S : Finset ℕ) (regs : Fin R → Word) := ∀i,Inside S (regs i)
theorem Within.mono {S T : Finset ℕ} {g : Fin R → Word} (old : Within S g) (sub : S⊆T) :
    Within T g := fun i j eq => sub (old i j eq)
theorem Within.put {S : Finset ℕ} {g : Fin R → Word} (old : Within S g) (i : Fin R)
    {v : Word} (ok : Inside S v) : Within S (Function.update g i v) := by
  intro j;by_cases eq : j=i
  · subst j;simpa using ok
  simpa [Function.update_of_ne eq] using old j

structure Sealed (D : Finset ℕ) (s : Store R F) : Prop where
  valid : D⊆s.heap.keys
  ports : Within (s.heap.keys \ D) s.reg
  rows : ∀ {i r},i∉D → s.heap.lookup i=some r → Within (s.heap.keys \ D) r

theorem Sealed.guard (old : Sealed D s) : Guard D s := by
  refine ⟨old.valid,fun i j hj h => (Finset.mem_sdiff.mp (old.ports i j h)).2 hj,?_⟩
  exact fun miss rd i j hj h => (Finset.mem_sdiff.mp (old.rows miss rd i j h)).2 hj

theorem Sealed.put (old : Sealed D s) (i : Fin R) {v : Word} (ok : Inside (s.heap.keys \ D) v) :
    Sealed D ⟨Function.update s.reg i v,s.heap⟩ := ⟨old.valid,old.ports.put i ok,old.rows⟩

theorem Sealed.insert (old : Sealed D s) {i : ℕ} {r : Fin F → Word}
    (ok : Within (s.heap.keys \ D) r) :
    Sealed D ⟨s.reg,s.heap.insert i r⟩ := by
  have sub : s.heap.keys⊆(s.heap.insert i r).keys :=
    fun _ hi => Finmap.mem_insert.mpr (.inr hi)
  have grow := Finset.sdiff_subset_sdiff sub (Finset.Subset.refl D)
  refine ⟨old.valid.trans sub,old.ports.mono grow,?_⟩
  intro j v miss rd
  change (s.heap.insert i r).lookup j=some v at rd
  by_cases eq : j=i
  · subst j
    rw [Finmap.lookup_insert] at rd
    obtain rfl := Option.some.inj rd
    exact ok.mono grow
  rw [Finmap.lookup_insert_of_ne _ eq] at rd
  exact (old.rows miss rd).mono grow

theorem Sealed.ptr (old : Sealed D s) {r : Fin R} {i : ℕ} (ptr : s.reg r=.ptr i) :
    i∉D := (Finset.mem_sdiff.mp (old.ports r i ptr)).2

theorem Sealed.allocate (old : Sealed D s) (r : Fin R) {i : ℕ} (fresh : i∉s.heap.keys) :
    Sealed D ⟨Function.update s.reg r (.ptr i),s.heap.insert i (fun _ => .nil)⟩ := by
  have more := old.insert (i:=i) (r:=fun _ => .nil) (by intro f j eq;contradiction)
  apply more.put
  intro j eq
  cases eq
  exact Finset.mem_sdiff.mpr ⟨Finmap.mem_insert.mpr (.inl rfl),fun hit => fresh (old.valid hit)⟩

theorem sealed_step {M : PointerMachine} {x y : M.State} (ok : Sealed D (data x))
    (safe : Allowed true (M.code x.pc)) (ran : M.step x=some y) : Sealed D (data y) := by
  cases op : M.code x.pc with
  | halt => simp [PointerMachine.step,op] at ran
  | release _ _ => simp [op,Allowed] at safe
  | clear _ _ | constant _ _ _ =>
    simp [PointerMachine.step,op] at ran;subst y;apply ok.put;intro i eq;contradiction
  | copy _ _ _ => simp [PointerMachine.step,op] at ran;subst y;exact ok.put _ (ok.ports _)
  | equal _ _ _ _ => simp [PointerMachine.step,op] at ran;subst y;exact ok
  | arithmetic _ u v _ _ | less u v _ _ =>
    cases a : x.reg u <;> cases b : x.reg v <;> simp [PointerMachine.step,op,a,b] at ran
    subst y
    first | exact ok | apply ok.put;intro i eq;contradiction
  | alloc r _ => simp [PointerMachine.step,op] at ran;subst y;exact ok.allocate r (fresh_not_mem x)
  | read r f d _ | write r f d _ =>
    cases pc : x.reg r <;> simp [PointerMachine.step,op,pc] at ran
    rename_i i
    have miss := ok.ptr (r:=r) pc
    cases rd : x.heap.lookup i <;> simp [rd] at ran
    subst y
    first | exact ok.put _ (ok.rows miss rd f) | exact ok.insert ((ok.rows miss rd).put f (ok.ports d))

theorem Sealed.runs {P : Routine R F} {cost peak : ℕ} (ok : Sealed D s)
    (grows : Growing P) (path : P.Runs s t cost peak) : Sealed D t := by
  have go {x y : P.machine.State} {n m} (seq : Trace P.machine x y n m) :
      Sealed D (data x) → Sealed D (data y) := by
    induction seq with
    | refl => exact id
    | step op _ ih => exact fun cur => ih (sealed_step cur (grows _) op)
    | weaken _ _ _ ih => exact ih
  obtain ⟨_,_,seq⟩ := path
  exact go seq ok

end DCH.PointerMachine.Reserve
