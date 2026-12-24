module

public import DCH.Merger.Machine.ScanPivotDynamicCarry
import Mathlib.Tactic

/-! Bound live tree storage and all auxiliary credit, including interrupted digits and suspended narrow brackets. A saved finger is bounded even if its pointed subtree is counted a second time. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical

namespace Ordinary
open Dynamic
open ProbeTree.Replay

variable {S T : Finset Point} {G : Finset Shortcut} {p q : SiteEnd S T G}
  {s : PayloadState S} {heap : Storage} {loc : Point → ℕ}
  {xs : List ℕ} {f : PayloadQuery s p q} {z : Index} {spent : ℕ} {old : Ptr → Bool × Bool}

def held : Body Ptr → ℕ
  | .rise t => nodes t
  | .strip (h:=h) xs => (2*2^h-1)*xs.length
  | .down (h:=h) _ => 2*2^h-1
  | .end_ => 0

theorem held_le (u : Body Ptr) : held u≤2*u.rows.length := by
  cases u with
  | rise t =>
    rw [held,Body.rows,Dynamic.values,widths,←Nat.mul_assoc]
    exact (room t).1
  | strip xs =>
    rw [held,Body.rows,widths,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  | down b => rw [held,Body.rows,Block.width];omega
  | end_ => exact Nat.zero_le _

def cells : Descriptor → ℕ
  | .ordinary z => nodes z.tree+held z.finger.body+16
  | .joined z _ _ => nodes z.left+z.fresh.length+nodes z.right+24

theorem storage {d : Descriptor} {amount : ℕ} (win : Window heap loc s.rows xs)
    (ok : Ready heap xs s d amount) :
    cells d ≤ 24*(1+s.rows.size) ∧ amount≤60000*(1+s.rows.size) := by
  cases ok with
  | @ordinary z spent prev _ index_ _ =>
    obtain ⟨seq,len,_,l,r,h,_,ptr⟩ := index_
    obtain ⟨tree_,cost⟩ := Dynamic.space z.tree
    rw [seq,List.length_map] at tree_ cost
    have item_ := held_le z.finger.body
    have fit := ptr.seq.1
    have size : r≤s.rows.size := ptr.valid.bounded
    have := state_moves_bound s.state
    change _ ∧ Dynamic.bank z.tree+account s.state spent ≤ _
    rw [cells,account]
    omega
  | @joined z a b start _ _ valid_ =>
    obtain ⟨tree_,cost⟩ := joined_space z
    rw [valid_.rows,List.length_map,win.length] at tree_ cost
    have stop := valid_.live.carried.1.bounded
    rw [cells,opening]
    refine ⟨by omega,?_⟩
    split
    · omega
    · rw [Junction.credit]
      have guard := (bracket s.state).bounded
      cases at_ : atPos s.state <;> rw [at_,fringe] at guard <;> rw [limit] <;> omega

end Ordinary

end DCH.Merger.Physical.PaperReplace.Direct.Junction
