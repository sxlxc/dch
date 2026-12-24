module

public import DCH.Unified.Bootstrap.Functor.Update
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


open Merger.Physical.BridgeCode (Atom Script ops)

def putRoots (inc : ℕ) : Script (Cabinet.R 2) 12 :=
  let h := rHdr 2
  ops [.read h 4 (rCur 2), .assignment (.constant inc (rTmp 2)),
    .assignment (.arithmetic .add (rCur 2) (rTmp 2) (rCur 2)),
    .write h 0 (rBank 2 9), .write h 2 (rBank 2 7), .write h 4 (rCur 2)]

def rootsRow (x : Image S j) (row : Fin 12 → Word) (n : ℕ) :=
  Function.update (Function.update (Function.update row 0 x.nav.root) 2 x.nav.nodes) 4 (.scalar n)

theorem putRoots_runs (inc : ℕ) (s : PointerMachine.Store (Cabinet.R 2) 12)
    {a n : ℕ} {row : Fin 12 → Word} (addr : s.reg (rHdr 2) = .ptr a)
    (read : s.heap.lookup a = some row) (hist : row 4 = .scalar n)
    (args : ∀ k, s.reg (rBank 2 k) = x.bank k) :
    ∃ t, ((putRoots inc).code (rTmp 2)).Runs s t 13 s.size ∧
      t.heap = s.heap.insert a (rootsRow x row (n+inc)) ∧
      t.reg (rHdr 2) = .ptr a ∧ t.reg (rNode 2) = s.reg (rNode 2) ∧
      ∀ k, t.reg (rBank 2 k) = x.bank k := by
  let regs := ((s.put (rCur 2) (.scalar n)).put (rTmp 2) (.scalar inc)).put (rCur 2) (.scalar (n+inc : ℕ))
  let t := PointerMachine.Store.mk regs.reg (s.heap.insert a (rootsRow x row (n+inc)))
  have root : s.reg (rBank 2 9) = x.nav.root := args 9
  have nodes : s.reg (rBank 2 7) = x.nav.nodes := args 7
  have ev : (putRoots inc).exec s = some t := by
    simp [putRoots, ops, Script.exec, Atom.exec, Assignment.eval, Arithmetic.eval, Store.put,
      t, regs, rootsRow, addr, read, hist, root, nodes, rBank, rCur, rTmp, rHdr,
      Fin.ext_iff, Cabinet.R, Finmap.insert_insert] at *
  refine ⟨t, ((putRoots inc).sound _ ev).1.mono (by simp [putRoots, ops, Script.cost]) le_rfl, rfl, ?_, ?_, ?_⟩
  · simpa [t, regs, Store.put, rCur, rTmp, rHdr] using addr
  · simp [t, regs, Store.put, rCur, rTmp, rNode]
  · intro k
    have nc : rBank 2 k ≠ rCur 2 := by simp [Fin.ext_iff, rBank, rCur]; omega
    have nt : rBank 2 k ≠ rTmp 2 := by simp [Fin.ext_iff, rBank, rTmp]; omega
    simp [t, regs, Store.put, nc, nt, args]

end DCH.Unified.Bootstrap.Functor
