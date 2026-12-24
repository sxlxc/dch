module

public import DCH.Unified.Merger.GuardWindowBridge.Ports
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindowBridge
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands GuardWindow
open FingerTree24Mut (Step)
open scoped Classical

namespace Forward
variable {m n : ℕ}

def put (b : Fin n → Word) (j l : Fin n) (x y : Word) :=
  Function.update (Function.update b j x) l y

def twice (p : Routine m 10) (q : Routine n 10) (i k : Fin m) (j l : Fin n) :
    Routine (m+n) 10 :=
  .seq (Banks.right m n j) (p.bank n)
    (.seq (Banks.right m n j) (rCopy (Fin.castAdd n i) (Banks.right m n j))
      (.seq (Banks.right m n l) (rCopy (Fin.castAdd n k) (Banks.right m n l))
        (RegisterMap.program q (Banks.right m n))))

private theorem copy (a : Fin m → Word) (b : Fin n → Word) (h : Rows 10) (i : Fin m) (j : Fin n) :
    (rCopy (Fin.castAdd n i) (Banks.right m n j)).Runs (Banks.store a b h)
      (Banks.store a (Function.update b j (a i)) h) 1 h.keys.card := by
  have eq : (Banks.store a b h).put (Banks.right m n j) ((Banks.store a b h).reg (Fin.castAdd n i)) =
      Banks.store a (Function.update b j (a i)) h := by
    rw [Banks.left_reg,Store.put,Ports.right];rfl
  rw [← eq]
  exact rCopy_runs ..

theorem runs {p : Routine m 10} {q : Routine n 10} (i k : Fin m) (j l : Fin n)
    {s u : Store m 10} {b : Fin n → Word} {t : Store n 10} {d e x y : ℕ}
    (first : p.Runs s u d x) (next : q.Runs ⟨put b j l (u.reg i) (u.reg k),u.heap⟩ t e y) :
    (twice p q i k j l).Runs (Banks.store s.reg b s.heap) (Banks.store u.reg t.reg t.heap)
      (d+5+e) (max x y) := by
  have a := copy u.reg b u.heap i j
  have c := copy u.reg (Function.update b j (u.reg i)) u.heap k l
  have go := Routine.seq_runs (Banks.right m n j) (p.bank_runs b first)
    (Routine.seq_runs (Banks.right m n j) a
      (Routine.seq_runs (Banks.right m n l) c (Banks.right_runs (a:=u.reg) next)))
  have : u.heap.keys.card ≤ x := first.output_size
  exact go.mono (by omega) (by omega)

end Forward

end DCH.Unified.Merger.GuardWindowBridge
