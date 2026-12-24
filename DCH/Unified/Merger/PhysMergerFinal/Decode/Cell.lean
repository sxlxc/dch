module
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Split
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Loop
import Mathlib.Tactic

/-! Save the worklist tail across all marked probe turns. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Decode
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion Refine
open FingerTree24Mut (Step)

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {W : EdgeWindows S (discretize T H)} {s v : State} {g h f : Heap} {b : Bool}
  {z : SiteData} {p q : Word} {j : Job S T H} {d : BandJob} {i : ℕ}
open GuardWindowBridge Schedule
variable {e f' : EdgeEquality S T H}
  {js more : List (Job S T H)} {os xs ys : List Op}
  {rs : List (Report S T H)} {bs : List (StoredBand S T H)}
open DCH.Unified.JoinDelete MergerCharges CertRefine
open Refine.Stationary

def markedCell : Stationary.Code :=
  .seq cur (rRead cur 9 nextReg)
    (.seq cur (rWrite cur 9 stop) (.seq cur (markedLoop.bank 1) (rCopy nextReg cur)))

variable {s : State} {a b : Contact.Bank} {z : SiteData} {p q l r w : Word}
  {out : Triple} {k limit : ℕ}

theorem markedCell_runs (head : s.reg (port 0) = .ptr z.addr) (zero : saved s (arg 9) = .nil)
    (rd : s.heap.lookup z.addr = some (siteRow z p q l r w)) (old : Word)
    (run : markedLoop.Runs (packScan (alone s z p q l r) a b) out k limit) :
    markedCell.Runs (extend (packScan s a b) old) (resume out w) (k+6) limit ∧
    SweepAudit markedCell (extend (packScan s a b) old) (resume out w) (k+6) limit ∧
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
  rw [Stationary.next] at copy
  have cap : s.size ≤ limit := by
    have le := run.input_size
    change (s.heap.insert z.addr (siteRow z p q l r)).keys.card ≤ limit at le
    rwa [keys_insert_card_of_mem _ (Finmap.mem_of_lookup_eq_some rd)] at le
  have result : markedCell.Runs (extend (packScan s a b) old) (resume out w) (k+6) limit := by
    have last := Routine.seq_runs cur (markedLoop.bank_runs (fun _ : Fin 1 => w) run) copy
    exact (Routine.seq_runs cur read (Routine.seq_runs cur write last)).mono (by omega)
      (max_le cap (max_le cap (max_le le_rfl run.output_size)))
  exact ⟨result,sweep_audit result,by simp [resume,Store.put]⟩



end DCH.Unified.Merger.PhysMergerFinal.Start.Decode
