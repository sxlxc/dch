module

public import DCH.Unified.Bootstrap.Functor.LineTicket
import Mathlib.Tactic

/-! Port zero of the line allocator shares the temporary cabinet slot.
Port one updates the chain head in place. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}

open IntervalTree Sentinels.Symbolic PolyPage PolyPageOps PolyFleet
open RecordKeys.VerticalPathMachine (nodeId)


open Merger.Physical.BridgeCode (Script Atom ops)
open PolyNavAlloc

def lineMap (J : PhysJoinDelete M) (S : PhysSecondary hp X) : Fin (NavRegs S) ↪ Fin (Regs J S) :=
  route J S (by unfold WorkRegs RunRegs; omega)
    (fun i => if i = nR S 0 then some 10 else if i = nR S 1 then some 8 else none)
    (by intro i k v hi hk; split_ifs at hi hk <;> simp only [Option.some.injEq] at hi hk <;> omega)

theorem line_args (J : PhysJoinDelete M) (S : PhysSecondary hp X) :
    lineMap J S (nR S 0) = saved J S 10 ∧ lineMap J S (nR S 1) = saved J S 8 := by
  simp [lineMap, route, nR, Fin.ext_iff]

def remember (J : PhysJoinDelete M) (S : PhysSecondary hp X) : Script (Regs J S) 12 :=
  ops [.assignment (.copy (ticketMap J S 18) (saved J S 10))]

def oldTest (J : PhysJoinDelete M) (S : PhysSecondary hp X) : Comparison (Regs J S) :=
  .equal (ticketMap J S 25) (saved J S 10)

def lineStep (J : PhysJoinDelete M) (S : PhysSecondary hp X) : Code J S :=
  .branch (oldTest J S) ((remember J S).code (guard J S))
    (.seq (guard J S) ((remember J S).code (guard J S))
      (RegisterMap.program (allocLineRec S) (lineMap J S)))

def LineKeep (s t : Mem J S) := ∀ i, i ∉ Set.range (lineMap J S) → t.reg i = s.reg i

theorem LineKeep.bank {s t : Mem J S} (keep : LineKeep s t) (i : Fin 16) (h : i ≠ 8) (g : i ≠ 10) :
    t.reg (saved J S i) = s.reg (saved J S i) := by
  apply keep
  rintro ⟨k, eq⟩
  have e := congrArg Fin.val eq
  simp only [lineMap, route, Function.Embedding.coeFn_mk] at e
  split_ifs at e <;> simp [saved, low, rBank, Cabinet.R] at e <;> omega

theorem LineKeep.low_eq {s t : Mem J S} (keep : LineKeep s t) (i : Fin (Cabinet.R 2)) (hi : i.val < 6) :
    t.reg (low J S i) = s.reg (low J S i) := by
  apply keep
  rintro ⟨k, eq⟩
  have e := congrArg Fin.val eq
  simp only [lineMap, route, Function.Embedding.coeFn_mk] at e
  split_ifs at e <;> simp [saved, low, rBank, Cabinet.R] at e <;> omega

theorem remember_runs (s : Mem J S) :
    ∃ t, ((remember J S).code (guard J S)).Runs s t 2 s.size ∧ t.heap = s.heap ∧
      LineKeep s t ∧ t.reg (saved J S 10) = s.reg (ticketMap J S 18) ∧
      t.reg (saved J S 8) = s.reg (saved J S 8) := by
  let t := s.put (saved J S 10) (s.reg (ticketMap J S 18))
  have ev : (remember J S).exec s = some t := rfl
  refine ⟨t, ((remember J S).sound _ ev).1, rfl, ?_, by simp [t, Store.put], ?_⟩
  · intro i hi
    have ne : i ≠ saved J S 10 := fun eq => hi ⟨_, (line_args J S).1.trans eq.symm⟩
    simp [t, Store.put, ne]
  · have ne : saved J S 8 ≠ saved J S 10 := by intro e; have := congrArg Fin.val e; simp [saved, low, rBank] at this
    simp [t, Store.put, ne]

theorem line_hit (s : Mem J S) (test : s.reg (ticketMap J S 25) = .nil)
    (nil : s.reg (saved J S 10) = .nil) :
    ∃ t, (lineStep J S).Runs s t 154 (s.size + 6) ∧ t.heap = s.heap ∧
      LineKeep s t ∧ t.reg (saved J S 10) = s.reg (ticketMap J S 18) ∧
      t.reg (saved J S 8) = s.reg (saved J S 8) := by
  obtain ⟨t, run, eq, keep, pin, carry⟩ := remember_runs s
  have branch : (oldTest J S).target s = some true := by simp [oldTest, Comparison.target, test, nil]
  exact ⟨t, (Routine.branch_runs branch run).mono (by decide) (by omega), eq, keep, pin, carry⟩

theorem line_miss (s : Mem J S) (test : s.reg (ticketMap J S 25) = .scalar 1)
    (nil : s.reg (saved J S 10) = .nil) :
    ∃ v : PointerMachine.Store (NavRegs S) 12, v.heap = s.heap ∧
      v.reg (nR S 0) = s.reg (ticketMap J S 18) ∧ v.reg (nR S 1) = s.reg (saved J S 8) ∧
      ∀ z, (allocLineRec S).Runs v z 150 (v.size + 6) →
      ∃ t, (lineStep J S).Runs s t 154 (s.size + 6) ∧ t.heap = z.heap ∧ LineKeep s t ∧
        t.reg (saved J S 10) = z.reg (nR S 0) ∧ t.reg (saved J S 8) = z.reg (nR S 1) := by
  obtain ⟨t, run, eq, keep, pin, carry⟩ := remember_runs s
  have branch : (oldTest J S).target s = some false := by simp [oldTest, Comparison.target, test, nil]
  obtain ⟨a, b⟩ := line_args J S
  refine ⟨RegisterMap.gather (lineMap J S) t, eq, ?_, ?_, ?_⟩
  · change t.reg (lineMap J S _) = _; rw [a, pin]
  · change t.reg (lineMap J S _) = _; rw [b, carry]
  intro z go
  obtain ⟨y, step, same, inside, outside⟩ := regMap_emb_runs _ (lineMap J S) t go
  have size : (RegisterMap.gather (lineMap J S) t).size = s.size :=
    congrArg (fun r : Rows 12 => r.keys.card) eq
  rw [size] at step
  refine ⟨y, (Routine.branch_runs branch (Routine.seq_runs (guard J S) run step)).mono
    (by decide) (by omega), same,
    fun i hi => (outside i hi).trans (keep i hi), ?_, ?_⟩
  · rw [← a, inside]
  · rw [← b, inside]

end DCH.Unified.Bootstrap.Functor
