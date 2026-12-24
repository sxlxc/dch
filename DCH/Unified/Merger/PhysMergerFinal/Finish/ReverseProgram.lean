module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Prefix
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
open Start.Refinement (First)

/-- Both sweeps support historical lines whose brackets meet at consecutive covered locators. -/
theorem historical_inputs {root I J K G u side flip p xs h f s out}
    (job : Start.Work root I J K G u side flip p xs h f s out)
    (guard : Guarded job.x I K) (tags : TaggedCuts job.x) :
    Start.Refinement.Conditions job := by
  exact ⟨keys job,guard,walls tags⟩

/-- The code after the first sweep receives the verified right-to-left
list, the saved edit registers and a separate log of crossings. -/
structure ReverseProgram (P : Invariant) where
  action : Bool → Bool → Repair.Suite
  inputs : ∀ {root I J K G u side flip p xs h f s out}
    (job : Start.Work root I J K G u side flip p xs h f s out),
    P.holds job.x I K → Start.Refinement.Conditions job
  reserve : ℕ
  save : Fin 3 ↪ Fin reserve
  observer : Observer P save
  C : ℕ
  fits : peak 0 ≤ C
  code : Bool → Bool → Code (room reserve)
  runs : ∀ {D root I K u k h J G side p xs flip f} {s mid : Start.CursorMem},
    PerturbedEdit I K side p xs J G flip →
    Split s.heap h f →
    s.reg (Start.cursorArg 0) = .ptr (u p) →
    s.reg (Start.cursorArg 9) = .ptr root →
    DirStored10 D f (I.points ∪ xs.toFinset) →
    Supplied D f (s.reg (Start.cursorArg 1)) flip xs →
    (Start.prepare flip side).Runs s mid (Start.fullRate*(1+xs.length))
      (Start.space*(volume I + xs.length) + f.keys.card) →
    ∀ {out} (job : Start.Work root I J K G u side flip p xs h f s.base out)
      (a : Start.Enclosed job mid) (r : State (room reserve)) n,
    Remembered h (u p) root (r.reg ∘ shelf reserve ∘ save) →
    observer.saved job (r.reg ∘ shelf reserve) →
    Start.Built job → (P.holds job.x I K ∧ AtView D root I K u k h job.x p) → (∀ᶠ τ in levels, Nonempty (First a (middle r) n τ)) →
    r.size ≤ peak 0 * (volume I + xs.length) + f.keys.card →
    ∃ t m, (code flip side).Runs r t m (C * (volume I + xs.length) + f.keys.card) ∧
      WireInput P D (P.pricing.balance I K job.x) C (n+1+m) job (bank t) (action flip side)

def ReverseProgram.producer {P : Invariant} (c : ReverseProgram P) : Producer P where
  action := c.action
  reserve := room c.reserve
  save := c.save.trans (vault c.reserve)
  observer := c.observer.lift (vault c.reserve)
  C := c.C
  code flip side := .seq (arg (room c.reserve) 19) (prefixCode c.reserve side) (c.code flip side)
  runs := by
    intro D root I K u k h J G side p xs flip f s mid legal split ptr top dir packet
      before out job built held enc y eq bits scratch memo seen
    obtain ⟨a⟩ := enc
    have cond := c.inputs job held.1
    obtain ⟨r,n,go,stable,after_⟩ :=
      prefix_runs a before.output_size legal cond y eq bits 0 c.reserve scratch
    obtain ⟨t,m,run,stage⟩ := c.runs legal split ptr top dir packet before job a r n
      (by
        have eq' : r.reg ∘ shelf c.reserve ∘ c.save = scratch ∘ (c.save.trans (vault c.reserve)) :=
          funext (fun i => stable _)
        rw [eq'];exact memo)
      (by
        have eq' : r.reg ∘ shelf c.reserve = scratch ∘ vault c.reserve := funext stable
        rw [eq'];exact seen)
      built held after_ go.output_size
    have le := c.fits
    have bound := Nat.add_le_add_right (Nat.mul_le_mul_right (volume I + xs.length) le) f.keys.card
    exact ⟨t,_,(Routine.seq_runs _ go run).mono le_rfl (max_le bound le_rfl),stage⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish
