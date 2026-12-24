module
public import DCH.Unified.Merger.DisjointCoreWindow.GuardedEdit
public import DCH.Unified.Merger.DisjointCoreWindow.WindowAllowance
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open SideQueue RetireQueue TaggedLane CutList
variable {s t v : Store R_win 10} {x data : Data} {f : Heap} {zs : List SiteData}
  {r : ℕ} {b flip : Bool} {I J : Inputs} {K G : Finset Point} {p : Point} {xs : List Point}
  {u u' : Name} {a : Anchors} {lo hi : Loc}

namespace GuardedEdit
variable (out : GuardedEdit r I J K G b flip p xs u u' f x data a lo hi zs v s t)
include out

theorem locators (d : Bool) (q : Loc) (m : q ∈ data.lane d) :
    (∃ row, t.heap.lookup q.cache = some row ∧ row 6 = .ptr q.addr) ∧
    (∃ row, t.heap.lookup q.node = some row ∧ row 7 = .ptr q.addr) ∧
    ∃ rec_, IndexedLoc t.heap q rec_ := by
  obtain ⟨_,⟨j,tag⟩,all⟩ := out.paths d
  obtain ⟨pre,post,eq⟩ := List.append_of_mem m
  obtain ⟨_,_,_,_,lk⟩ := TaggedLane.read tag eq
  exact ⟨(all q m).1,⟨_,lk,rfl⟩,(all q m).2⟩

theorem reserve :
    archiveReserve (data.archive false) + archiveReserve (data.archive true) +
      archiveReserve (side zs (!b)) ≤ x.reserve :=
  Nat.le.intro out.station.balance

/-- A sequence of paid splitter operations can spend only the retained
credit. The edited-side destructor's payment is counted separately. -/
theorem opening_credit {opened : List SiteData} {units work : ℕ}
    (pay : PacketPayment (side zs (!b)) opened units work) (cap : units ≤ 1+xs.length) :
    work + archiveReserve (data.archive false) + archiveReserve (data.archive true) +
      archiveReserve opened + archiveReserve (side zs b) ≤ x.reserve + C_win_res * (1+xs.length) := by
  have balance := out.station.balance
  have cost := pay.bound
  have room := Nat.mul_le_mul_left C_win_res cap
  omega

end GuardedEdit

end DCH.Unified.Merger.DisjointCoreWindow
