module
public import DCH.Unified.Merger.DisjointCoreWindow.OpeningPhysical
public import DCH.Unified.Merger.DisjointCoreWindow.WindowAllowance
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

open Opening SideQueue CutList RetireQueue

def C_win_space : ℕ := C_edit_space
/-- Keep the kernel from normalizing the entire splitter cost expression. -/
opaque windowRate (edit fixed fee : ℕ) : {n : ℕ // n = 2674 + (edit + fixed + 46 + 8) + fee} :=
  ⟨_,rfl⟩

def C_win : ℕ := (windowRate C_edit fixedCost C_win_res).val

theorem C_win_eq : C_win = 2674 + (C_edit + fixedCost + 46 + 8) + C_win_res :=
  (windowRate C_edit fixedCost C_win_res).property

variable {h : Heap} {m n w l r old : ℕ} {table : ℕ → Cursor.Ends}
  {zs ys : List SiteData} {gone : Finset ℕ} {xs : List Point}

theorem Opening.Batch.allowance (batch : Batch h table n zs ys m gone) :
    (∃ credit, archiveReserve ys ≤ archiveReserve zs + credit ∧
      credit ≤ C_win_res * (1+xs.length)) ↔ surcharge m ≤ C_win_res * (1+xs.length) := by
  rw [batch.reserve]
  constructor
  · rintro ⟨_,one,two⟩
    omega
  exact fun bound => ⟨_,le_rfl,bound⟩

private theorem expand {a k v c : ℕ} (e : v = k + c) {j : ℕ}
    (h : w + l + r + k ≤ old + a * (1+j)) :
    2674 + w + l + r + v ≤ old + (2674 + a) * (1+j) + c := by
  rw [Nat.add_mul]
  omega

theorem Opening.Batch.bill (batch : Batch h table n zs ys m gone)
    (before : w + l + r + archiveReserve zs ≤ old + (C_edit + fixedCost + 46 + 8) * (1+xs.length)) :
    2674 + w + l + r + archiveReserve ys ≤
      old + (2674 + (C_edit + fixedCost + 46 + 8)) * (1+xs.length) + surcharge m :=
  expand batch.reserve before

private theorem combine {a c e amount : ℕ} (h : w ≤ old + a * n + amount)
    (paid : amount ≤ c * n + e) : w ≤ old + (a+c)*n + e := by
  rw [Nat.add_mul]
  omega

theorem openWindow_amortized (batch : Batch h table n zs ys m gone)
    (before : w + l + r + archiveReserve zs ≤ old + (C_edit + fixedCost + 46 + 8) * (1+xs.length))
    {consumed : Finset Point}
    (funded : surcharge m ≤ C_win_res * (1+xs.length) + extra_core * consumed.card) :
    2674 + w + l + r + archiveReserve ys ≤
      old + C_win * (1+xs.length) + extra_core * consumed.card := by
  rw [C_win_eq]
  exact combine (batch.bill before) funded

open SplitterFast in
private theorem capacity : 68000 ≤ fastSplitter.C := by
  change 68000 ≤ cap
  unfold cap singleFee cutFee splitAllowance joinedFee C_mid C_build C_mut C_open K_pot K_step
  omega

private theorem rate {a k t i c : ℕ} (le : a*68000 ≤ a*k)
    (tree : a*k + 43 + i ≤ t) (walk : a*k + c + 64 ≤ i) :
    a * (1000 * 136) ≤ t + a * 78 := by
  rw [show 1000 * 136 = 68000 + 68000 by decide,Nat.mul_add]
  exact (Nat.add_le_add le le).trans (by omega)

theorem Opening.move_rate : surcharge 136 ≤ C_win_res :=
  rate (Nat.mul_le_mul_left rate_sp capacity) treeRate_le walk_room

theorem Opening.Batch.short (batch : Batch h table n zs ys m gone) (small : zs.length ≤ 32)
    (payload : (zs.map fun z => z.entries.length).sum ≤ 2 + 34*xs.length) :
    surcharge m ≤ C_win_res * (1+xs.length) := by
  have := batch.bound
  have le : m ≤ 136 * (1+xs.length) := by omega
  refine le_trans ?_ (Nat.mul_le_mul_right _ move_rate)
  simp only [surcharge,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ le)

end DCH.Unified.Merger.DisjointCoreWindow
