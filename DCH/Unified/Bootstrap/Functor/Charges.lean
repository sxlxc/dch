module

public import DCH.Unified.Bootstrap.Functor.Workspace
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

open IntervalTree Sentinels.Symbolic PolyPage PolyPageOps PolyFleet
open RecordKeys.VerticalPathMachine (nodeId)

open FunctorEpoch CostShadow

variable {ts ts' pool f : Rows 12} {dir : TicketState} {p : Point} {s t : Mem J S}
  {l : Layout j} {desk : EditStore} {cs : List SCall} {u' : Phase M hp j}
variable {a d : RunImage S} {v w : Mem J S} {q : Job S j}

def updateWork (S : PhysSecondary hp X) (ticket n primary line nav pool : ℕ) :=
  5 + ticket * n + 1 + (primary + 1 + (line + 1 + (2 * RunRegs S + 8 + (nav + 4 * pool + 20))))

theorem update_work (S : PhysSecondary hp X) {ticket n primary line nav pool budget : ℕ}
    (rate : ticket ≤ ticketInternRate + ticketLookupRate) (len : n ≤ budget)
    (pos : 1 ≤ budget) (short : line ≤ 154) :
    updateWork S ticket n primary line nav pool ≤
      nav + (primary + 4 * pool) + extraRate S * budget := by
  have h := Nat.mul_le_mul rate len
  have k := Nat.le_mul_of_pos_right (2 * RunRegs S + 190) pos
  unfold updateWork extraRate
  rw [show ticketInternRate + ticketLookupRate + 2 * RunRegs S + 190 =
    ticketInternRate + ticketLookupRate + (2 * RunRegs S + 190) by omega, Nat.add_mul]
  omega

theorem add_charge (J : PhysJoinDelete M) {w b' b j : ℕ}
    (pay : w + b' ≤ b + addRate J * (j + 1)) :
    2 * AddRegs J + 8 + w + b' ≤ b + primaryRate J * (j + 1) := by
  have h := Nat.le_mul_of_pos_right (2 * AddRegs J + 8) (show 0 < j + 1 by omega)
  unfold primaryRate
  simp only [Nat.add_mul] at h ⊢
  omega

theorem erase_charge (J : PhysJoinDelete M) {w b' b j e : ℕ}
    (pay : w + b' ≤ b + eraseRate J * (j + 1)) :
    2 * CatalogRegs J + 8 + w + b' ≤ b + primaryRate J * ((j + 1) + e) := by
  have h := Nat.le_mul_of_pos_right (2 * CatalogRegs J + 8) (show 0 < j + 1 by omega)
  refine le_trans ?_ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right (j+1) e)) b)
  unfold primaryRate
  simp only [Nat.add_mul] at h ⊢
  omega

end DCH.Unified.Bootstrap.Functor
