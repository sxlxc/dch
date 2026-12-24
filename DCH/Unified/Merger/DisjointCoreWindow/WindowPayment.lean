module
public import DCH.Unified.Merger.DisjointCoreWindow.WindowOutput
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open FingerTree24Mut (Step)
open PacketSite
open Cursor (At keys)
open SplitterFast (fastSplitter K_step)
open FingerTree24SplitJoin (Rep)

open Opening CutList RetireQueue SideQueue

private theorem settle {work l r balance start addition limit count : ℕ}
    (base : work + l + r + balance ≤ start + limit * count + addition)
    {rate : ℕ} (paid : addition ≤ rate * count) :
    work + l + r + balance ≤ start + (limit + rate) * count := by
  rw [Nat.add_mul,← Nat.add_assoc]
  exact base.trans (Nat.add_le_add_left paid _)

variable {s t q v : Mem} {x data : Data} {f : Heap} {zs ys : List SiteData}
  {r m : ℕ} {b flip : Bool} {I J : Inputs} {K G : Finset Point} {p : Point} {xs : List Point}
  {u u' : Name} {a : Anchors} {lo hi : Loc} {gone : Finset ℕ} {d : DisjointCoreTwoPhase.WindowData}
  {work : ℕ}

theorem WindowOutput.amortized
    (out : WindowOutput r I J K G b flip p xs u u' f x data a lo hi zs ys v q s t m gone d)
    (paid : work + archiveReserve (data.archive false) + archiveReserve (data.archive true) +
      archiveReserve ys ≤ x.reserve + (2674 + (C_edit + fixedCost + 46 + 8)) * (1+xs.length) +
        surcharge m) :
    work + archiveReserve (data.archive false) + archiveReserve (data.archive true) +
      archiveReserve ys ≤ x.reserve + C_win * (1+xs.length) := by
  rw [C_win_eq]
  exact settle paid (show surcharge m ≤ C_win_res * (1+xs.length) from out.phase.allowance)

theorem Scanned.short_payment
    (out : Scanned r I J K G b flip p xs u u' f x data a lo hi zs ys v q s t m gone)
    (payload : ((side zs (!b)).map fun z => z.entries.length).sum ≤ 2 + 34*xs.length)
    (paid : work + archiveReserve (data.archive false) + archiveReserve (data.archive true) +
      archiveReserve ys ≤ x.reserve + (2674 + (C_edit + fixedCost + 46 + 8)) * (1+xs.length) +
        surcharge m) :
    work + archiveReserve (data.archive false) + archiveReserve (data.archive true) +
      archiveReserve ys ≤ x.reserve + C_win * (1+xs.length) := by
  rw [C_win_eq]
  exact settle paid (out.batch.short out.edit.station.small payload)

end DCH.Unified.Merger.DisjointCoreWindow
