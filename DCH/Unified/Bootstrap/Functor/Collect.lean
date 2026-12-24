module

public import DCH.Unified.Bootstrap.Functor.AddPort
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}


variable {R : ℕ}

def triple (a b c : Fin R) (i : Fin 3) := if i = 0 then a else if i = 1 then b else c

def outputs (a b c : Fin R) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : Fin 3 ↪ Fin R :=
  ⟨triple a b c, by
    intro i k eq
    unfold triple at eq
    split_ifs at eq <;> omega⟩

def journalOutputs (J : PhysJoinDelete M) (S : PhysSecondary hp X) (add : Bool) :=
  outputs (low J S (rX 2)) (low J S (rY 2)) (if add then saved J S 5 else guard J S)
    (by exact (low J S).injective.ne (by decide))
    (by cases add <;> exact (low J S).injective.ne (by decide))
    (by cases add <;> exact (low J S).injective.ne (by decide))

def rootOutputs (J : PhysJoinDelete M) (S : PhysSecondary hp X) :=
  outputs (saved J S 7) (saved J S 9) (saved J S 10)
    ((low J S).injective.ne (by decide)) ((low J S).injective.ne (by decide))
    ((low J S).injective.ne (by decide))

def collect (dest : Fin 3 ↪ Fin (Regs J S)) {W : ℕ} (b : W ≤ AddRegs J + RunRegs S)
    (x y z : Fin W) : Code J S :=
  (fillBank dest (fun i => some (scratch J S b (triple x y z i)))).code (guard J S)

theorem collect_runs {W : ℕ} (dest : Fin 3 ↪ Fin (Regs J S))
    (small : ∀ i, SmallReg J S (dest i)) (b : W ≤ AddRegs J + RunRegs S)
    (x y z : Fin W) (s : Mem J S) :
    ∃ t, (collect dest b x y z).Runs s t 6 s.size ∧ t.heap = s.heap ∧
      t.reg (dest 0) = s.reg (scratch J S b x) ∧
      t.reg (dest 1) = s.reg (scratch J S b y) ∧
      t.reg (dest 2) = s.reg (scratch J S b z) ∧
      ∀ k, k ≠ dest 0 → k ≠ dest 1 → k ≠ dest 2 → t.reg k = s.reg k := by
  have dis : SeparateSources dest (fun i => some (scratch J S b (triple x y z i))) := by
    rintro i k h ⟨l, eq⟩
    exact (small l).outside b ⟨_, (Option.some.inj h).trans eq.symm⟩
  obtain ⟨t, go, eq, regs, keep⟩ := fillBank_runs dis s (guard J S)
  refine ⟨t, go, eq, regs 0, regs 1, regs 2, ?_⟩
  intro k a b c
  apply keep
  rintro ⟨i, rfl⟩
  fin_cases i <;> contradiction

theorem journal_small (J : PhysJoinDelete M) (S : PhysSecondary hp X) (add : Bool) :
    ∀ i, SmallReg J S (journalOutputs J S add i) := by
  intro i
  fin_cases i
  · exact low_small _
  · exact low_small _
  · cases add <;> exact low_small _

theorem roots_small (J : PhysJoinDelete M) (S : PhysSecondary hp X) :
    ∀ i, SmallReg J S (rootOutputs J S i) := by
  intro i
  fin_cases i <;> exact low_small _

def collectAdd (J : PhysJoinDelete M) (S : PhysSecondary hp X) : Code J S :=
  collect (journalOutputs J S true) (Nat.le_add_right _ _) (edit J 45) (edit J 5) (ctl J 2)

def collectErase (J : PhysJoinDelete M) (S : PhysSecondary hp X) : Code J S :=
  collect (journalOutputs J S false) (W := CatalogRegs J)
    (by unfold CatalogRegs UpdateRegs AddRegs RankRegs PairRegs; omega)
    (lowReg J (editBank J 45)) (lowReg J (editBank J 5)) (frontBank J 0)

def collectRoots (J : PhysJoinDelete M) (S : PhysSecondary hp X) : Code J S :=
  collect (rootOutputs J S) (Nat.le_add_left _ _)
    (PolyNav.port S 6) (PolyNav.port S 7) (PolyNav.port S 8)

end DCH.Unified.Bootstrap.Functor
