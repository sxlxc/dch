module

public import DCH.Unified.Bootstrap.Functor.DataOps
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


variable {s : Mem J S} {work peak : ℕ}

theorem add_dispatch {z : AddStore J}
    (run : (primaryAdd12 J).Runs (callStore s (addSrc J S)) z work peak) :
    ∃ t, (addPrimary J S).Runs s t (2 * AddRegs J + 8 + work) peak ∧ t.heap = z.heap ∧
      Sent s t (ledger J z) (z.reg (ctl J 2)) := by
  obtain ⟨v, first, eq, regs, prot⟩ :=
    invoke_runs s (Nat.le_add_right _ _) (addSrc_small J S) run
  obtain ⟨t, go, ht, a, b, c, other⟩ := collect_runs (journalOutputs J S true)
    (journal_small J S true) (Nat.le_add_right _ _) (edit J 45) (edit J 5) (ctl J 2) v
  exact ⟨t, (Routine.seq_runs (guard J S) first go).mono (by omega)
    (max_le le_rfl first.output_size), ht.trans eq, sent_of_collect prot
      (a.trans (regs _)) (b.trans (regs _)) (c.trans (regs _)) other⟩

theorem erase_dispatch {z : CatalogStore J}
    (run : (primaryErase12 J).Runs (callStore s (eraseSrc J S)) z work peak) :
    ∃ t, (erasePrimary J S).Runs s t (2 * CatalogRegs J + 8 + work) peak ∧ t.heap = z.heap ∧
      Sent s t (deskOf J z.base) (s.reg (saved J S 5)) := by
  have bound : CatalogRegs J ≤ AddRegs J + RunRegs S := by
    unfold CatalogRegs UpdateRegs AddRegs RankRegs PairRegs; omega
  obtain ⟨v, first, eq, regs, prot⟩ :=
    invoke_runs s bound (eraseSrc_small J S) run
  obtain ⟨t, go, ht, a, b, c, other⟩ := collect_runs (journalOutputs J S false)
    (journal_small J S false) bound (lowReg J (editBank J 45)) (lowReg J (editBank J 5))
    (frontBank J 0) v
  exact ⟨t, (Routine.seq_runs (guard J S) first go).mono (by omega)
    (max_le le_rfl first.output_size), ht.trans eq, sent_of_collect prot
      (a.trans (regs _)) (b.trans (regs _)) (c.trans (regs _)) other⟩

structure Returned (s t : Mem J S) (nodes root : Word) : Prop where
  nodesAt : t.reg (saved J S 7) = nodes
  rootAt : t.reg (saved J S 9) = root
  zero : t.reg (saved J S 10) = .nil
  node : t.reg (low J S (rNode 2)) = s.reg (low J S (rNode 2))
  hdr : t.reg (header J S) = s.reg (header J S)
  bank : ∀ k, k ≠ 7 → k ≠ 9 → k ≠ 10 → t.reg (saved J S k) = s.reg (saved J S k)

theorem replay_dispatch {z : RunStore S}
    (run : (replay S).Runs (callStore s (runSrc J S)) z work peak)
    (nil : z.reg (PolyNav.port S 8) = .nil) :
    ∃ t, (runAndCollect J S).Runs s t (2 * RunRegs S + 8 + work) peak ∧ t.heap = z.heap ∧
      Returned s t (z.reg (PolyNav.port S 6)) (z.reg (PolyNav.port S 7)) := by
  obtain ⟨v, first, eq, regs, prot⟩ :=
    invoke_runs s (Nat.le_add_left _ _) (runSrc_small J S) run
  obtain ⟨t, go, ht, a, b, c, other⟩ := collect_runs (rootOutputs J S)
    (roots_small J S) (Nat.le_add_left _ _) (PolyNav.port S 6) (PolyNav.port S 7) (PolyNav.port S 8) v
  have same (i : Fin (Cabinet.R 2)) (h7 : i ≠ rBank 2 7) (h9 : i ≠ rBank 2 9)
      (h10 : i ≠ rBank 2 10) : t.reg (low J S i) = s.reg (low J S i) :=
    (other _ ((low J S).injective.ne h7) ((low J S).injective.ne h9)
      ((low J S).injective.ne h10)).trans (prot _ (low_small _))
  refine ⟨t, (Routine.seq_runs (guard J S) first go).mono (by omega)
    (max_le le_rfl first.output_size), ht.trans eq, a.trans (regs _), b.trans (regs _),
    c.trans ((regs _).trans nil), same _ (by decide) (by decide) (by decide),
    same _ (by decide) (by decide) (by decide), ?_⟩
  intro k h7 h9 h10
  apply same <;> simp [Fin.ext_iff, rBank] at * <;> omega

end DCH.Unified.Bootstrap.Functor
