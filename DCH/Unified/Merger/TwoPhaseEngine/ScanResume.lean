module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanDetach
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands CertRefine ColumnRay PerturbCmp Overlay GuardWindowBridge Schedule
open TieBookWrapper (Heap)
open scoped Classical

namespace Stationary
abbrev width := (R_tp+R_tp)+R_tp
abbrev Code := Routine (width+1) 10
abbrev Mem := Store (width+1) 10
def cur := Fin.castAdd 1 (primary (port 0))
def stop := Fin.castAdd 1 (primary (slot (arg 9)))
def nextReg := Banks.right width 1 0
def extend (s : Triple) (w : Word) : Mem := s.extend (fun _ : Fin 1 => w)
def resume (out : Triple) (w : Word) := (extend out w).put cur w

def runCell : Code :=
  .seq cur (rRead cur 9 nextReg)
    (.seq cur (rWrite cur 9 stop) (.seq cur (scanLoop.bank 1) (rCopy nextReg cur)))

theorem next (s : Triple) (w : Word) : (extend s w).reg nextReg = w := Banks.right_reg ..

theorem save (s : Triple) (w v : Word) : (extend s w).put nextReg v = extend s v := by
  apply (Store.mk.injEq ..).mpr
  refine ⟨?_,rfl⟩
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have ne : Fin.castAdd 1 j ≠ nextReg := by
      intro eq
      have bad : j.val = width + 0 := congrArg Fin.val eq
      omega
    simp only [Function.update_of_ne ne]
    exact (Banks.left_reg ..).trans (Banks.left_reg s.reg (fun _ : Fin 1 => v) s.heap j).symm
  have eq : j = 0 := Subsingleton.elim _ _
  subst j
  exact (Function.update_self ..).trans (next s v).symm

variable {s : State} {a b : Contact.Bank} {z : SiteData} {p q l r w : Word}
  {out : Triple} {k limit : ℕ}

theorem runCell_runs (head : s.reg (port 0) = .ptr z.addr) (zero : saved s (arg 9) = .nil)
    (rd : s.heap.lookup z.addr = some (siteRow z p q l r w)) (old : Word)
    (run : scanLoop.Runs (packScan (alone s z p q l r) a b) out k limit) :
    runCell.Runs (extend (packScan s a b) old) (resume out w) (k+6) limit ∧
    SweepAudit runCell (extend (packScan s a b) old) (resume out w) (k+6) limit ∧
    (resume out w).reg cur = w := by
  let t := packScan s a b
  have ptr (d) : (extend t d).reg cur = .ptr z.addr :=
    (Banks.left_reg ..).trans ((packScan.get ..).trans head)
  have nil : (extend t w).reg stop = .nil :=
    (Banks.left_reg ..).trans ((packScan.get ..).trans zero)
  have read := rRead_runs _ _ 9 nextReg (ptr old) rd
  change (rRead cur 9 nextReg).Runs (extend t old) ((extend t old).put nextReg w) 1 s.size at read
  rw [save] at read
  have write := rWrite_runs _ _ 9 stop (ptr w) rd
  have row : Function.update (siteRow z p q l r w) 9 .nil = siteRow z p q l r := by
    funext i;fin_cases i <;> rfl
  rw [nil,row] at write
  have copy := rCopy_runs (extend out w) nextReg cur
  rw [next] at copy
  have cap : s.size ≤ limit := by
    have le := run.input_size
    change (s.heap.insert z.addr (siteRow z p q l r)).keys.card ≤ limit at le
    rwa [keys_insert_card_of_mem _ (Finmap.mem_of_lookup_eq_some rd)] at le
  have result : runCell.Runs (extend (packScan s a b) old) (resume out w) (k+6) limit := by
    have last := Routine.seq_runs cur (scanLoop.bank_runs (fun _ : Fin 1 => w) run) copy
    exact (Routine.seq_runs cur read (Routine.seq_runs cur write last)).mono (by omega)
      (max_le cap (max_le cap (max_le le_rfl run.output_size)))
  exact ⟨result,sweep_audit result,by simp [resume,Store.put]⟩

end Stationary
end DCH.Unified.Merger.TwoPhaseEngine.Refine
