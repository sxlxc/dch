module

public import DCH.Unified.Bootstrap.Functor.CopyBank
public import DCH.Unified.Bootstrap.Functor.AddRuns
public import DCH.Unified.Bootstrap.Functor.Replay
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


variable {W : ℕ}

def scratch (J : PhysJoinDelete M) (S : PhysSecondary hp X) {W : ℕ}
    (bound : W ≤ AddRegs J + RunRegs S) : Fin W ↪ Fin (Regs J S) where
  toFun i := ⟨Cabinet.R 2 + TicketRegs + i.val, by unfold Regs WorkRegs; omega⟩
  inj' := by intro i k e; exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))

abbrev addMap (J : PhysJoinDelete M) (S : PhysSecondary hp X) :=
  scratch J S (Nat.le_add_right (AddRegs J) (RunRegs S))
abbrev eraseMap (J : PhysJoinDelete M) (S : PhysSecondary hp X) :=
  scratch J S (W := CatalogRegs J) (by unfold CatalogRegs UpdateRegs AddRegs RankRegs PairRegs; omega)
abbrev replayMap (J : PhysJoinDelete M) (S : PhysSecondary hp X) :=
  scratch J S (Nat.le_add_left (RunRegs S) (AddRegs J))

def SmallReg (J : PhysJoinDelete M) (S : PhysSecondary hp X) (k : Fin (Regs J S)) :=
  k.val < Cabinet.R 2 + TicketRegs

theorem low_small (i : Fin (Cabinet.R 2)) : SmallReg J S (low J S i) :=
  Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right ..)

theorem saved_small (i : Fin 16) : SmallReg J S (saved J S i) := low_small _

theorem ticket_small (i : Fin TicketRegs) : SmallReg J S (ticketMap J S i) := by
  simp only [SmallReg, ticketMap, route, Function.Embedding.coeFn_mk]
  split_ifs <;> simp [saved, low, rBank, Cabinet.R] <;> omega

theorem SmallReg.outside {k} (h : SmallReg J S k) (b : W ≤ AddRegs J + RunRegs S) :
    k ∉ Set.range (scratch J S b) := by
  rintro ⟨i, rfl⟩
  exact Nat.not_lt_of_le (Nat.le_add_right _ i.val) h

def invoke {W : ℕ} (b : W ≤ AddRegs J + RunRegs S) (src : Fin W → Option (Fin (Regs J S)))
    (P : Routine W 12) : Code J S :=
  .seq (guard J S) ((fillBank (scratch J S b) src).code (guard J S))
    (RegisterMap.program P (scratch J S b))

def callStore (s : Mem J S) (src : Fin W → Option (Fin (Regs J S))) : PointerMachine.Store W 12 :=
  ⟨fun i => wordOf s.reg (src i), s.heap⟩

def Protected (s t : Mem J S) := ∀ k, SmallReg J S k → t.reg k = s.reg k

theorem invoke_runs (s : Mem J S) (b : W ≤ AddRegs J + RunRegs S)
    {src : Fin W → Option (Fin (Regs J S))} (separate : ∀ i k, src i = some k → SmallReg J S k)
    {P : Routine W 12} {z : PointerMachine.Store W 12} {work peak : ℕ}
    (run : P.Runs (callStore s src) z work peak) :
    ∃ t, (invoke b src P).Runs s t (2*W+1+work) peak ∧
      t.heap = z.heap ∧ (∀ i, t.reg (scratch J S b i) = z.reg i) ∧ Protected s t := by
  obtain ⟨v, first, heap, regs, out⟩ := fillBank_runs
    (ι := scratch J S b) (src := src) (fun i k h => (separate i k h).outside b) s (guard J S)
  have eq : RegisterMap.gather (scratch J S b) v = callStore s src := by
    unfold RegisterMap.gather callStore
    rw [heap]; exact congrArg (fun reg => PointerMachine.Store.mk reg s.heap) (funext regs)
  have le : s.size ≤ peak := run.input_size
  rw [← eq] at run
  obtain ⟨t, go, post, inside, keep⟩ := PolyNavAlloc.regMap_emb_runs _ (scratch J S b) v run
  exact ⟨t, (Routine.seq_runs (guard J S) first go).mono le_rfl (max_le le le_rfl),
    post, inside, fun k hk => (keep k (hk.outside b)).trans (out k (hk.outside b))⟩

end DCH.Unified.Bootstrap.Functor
