module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseActions
public import DCH.Unified.Merger.PhysMergerFinal.Selective.Measured
import Mathlib.Tactic


@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical

open Historical DisjointCoreWindow
set_option maxHeartbeats 600000

open SpineCore SpineCore.Init
private theorem column_charge {n a b m : ℕ} (speed : ℕ) (left : a ≤ 1035*n+m)
    (right : b ≤ 1035*n+m) :
    speed*a+2+1+(speed*b+2) ≤ speed*(20000*n)+5+2*speed*m := by
  have h := Nat.mul_le_mul_left speed (show a+b ≤ 20000*n+(m+m) by omega)
  simp only [Nat.mul_add] at h
  rw [Nat.mul_assoc 2]
  omega

variable {J : Inputs} {G : Finset Point} {x : Data}
  {ticks n : ℕ} {w : SpineBack.Window}

/-- The measured refresh fits its usual work allowance plus the actual
shortcut sweep costs, paid once in each direction. -/
theorem measured_bound
    (bill : ∀ᶠ τ in levels, ∀ d,
      Selective.bill x τ (Axis.columns τ (painted τ J G) x) d w.sites.mid ≤
        1035 * w.sites.mid.length + ticks)
    (used : ∀ᶠ τ in levels, n ≤ Selective.Visible.charge x w (painted τ J G) τ) :
    n ≤ Selective.work w + 2 * Selective.speed * ticks := by
  obtain ⟨τ,billed,cost⟩ := (bill.and used).exists
  have b := column_charge Selective.speed (billed false) (billed true)
  unfold Selective.Visible.charge Selective.pairCost Selective.ticks at cost
  unfold Selective.work Selective.workAt
  omega

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
