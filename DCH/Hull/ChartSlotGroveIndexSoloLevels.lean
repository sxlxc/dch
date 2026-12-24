module

public import DCH.Hull.ChartSlotGroveIndexSoloActive
import Mathlib.Tactic

/-! Assemble the two counted level headers from the unchanged metadata and the newly spliced threads. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
open PointerMachine HeapFrame JoinDelete
open Merger.Physical (Cell)
open Merger.Physical.SharedHandle.Alignment (Item locate locate_mem addresses)
open Merger.Physical.SharedHandle.Creation (headers cells)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read)
open scoped Classical

variable {H K J : Rows 9} {i j n : ℕ} {x y : Cell} {e : Item} {p : Point}
variable {q : Model}

namespace Join
open Wire (Mounted)
variable {d : JoinDelete.Physical.Directory} {S T : Finset Point} {A B : List Cell}
  {l r child leaf root : ℕ} {side : Bool} {a : Descent.Machine}
  {fork : Mounted H K d S T A B l r child leaf root}
  (issued : Wire.Issued fork x p side J a)
  (outside : p∉(ite (side=true) S T))
variable {G M : Rows 9} {t u : Descent.Machine} {pre post xs : List Cell}
  {res : Replaced fork x p side outside J a G t}
open Merger.Physical.SharedHandle.Retained (read_live)
variable {b : Descent.Machine} {U V W : Rows 9} {P Q L R : List Cell}
  {z : Cell} {zs : List Upper.Promotion} {ok : Resident outside res pre post xs y u M}



open JoinDelete.Physical
open Grove.Prepare.Operand.Index (Indexed)
local notation "q_" => (model res.issued outside)
local notation "lc_" => fork.fork.lowerCache
local notation "uc_" => fork.fork.upperCache
local notation "all_" => (ite (side=true) S T)
local notation "left_" => (S.erase p)
local notation "right_" => (T.erase p)
local notation "below_" => (pre++xs++post)
local notation "above_" => (P++Upper.above zs++Q)
local notation "priv_" => (L++Upper.aside zs++R)
local notation "bot_" => (ite (side=true) A [])
local notation "peer_" => (ite (side=true) [] B)

variable (snd : Second outside ok b U V W P Q L R z zs)
    (src : Children H d S T l r A B)
    (single : (if side=true then T else S)={p}) (pt : x.point=p)

open Merger.Physical.SourceSplice (nextAt reverseLast ptr lastAddr)
open Merger.Physical.SharedHandle.Creation (lookup_of_fields)
open Merger.Physical (head)
include snd in
theorem Second.level {dir a b : ℕ} {X Y : List Cell} (index : Grove.Prepare.Operand.Index.Indexed fork)
    (hi : i∈[root,child,leaf]) (old : JoinLevel.Root K i dir a b X) (now : Counted W i Y) :
    JoinLevel.Root W i dir a b Y := by
  have copy (f : Fin 9) (safe : f≠1 ∧ f≠2 ∧ f≠8) :
      FingerTree.Code.read W i f=some (JoinLevel.header dir a b X f) :=
    (snd.keptHead outside index hi f (.inr safe)).trans (Option.map_eq_some_iff.mpr ⟨_,old.data,rfl⟩)
  refine ⟨lookup_of_fields ?_,now.chain⟩
  intro f
  fin_cases f
  · exact copy 0 (by decide)
  · change FingerTree.Code.read W i 1=some (head Y)
    rw [←show nextAt (Y.map Cell.addr) .nil=head Y by cases Y <;> rfl]
    exact now.chain.forward.1
  · exact now.count
  · exact copy 3 (by decide)
  · exact copy 4 (by decide)
  · exact copy 5 (by decide)
  · exact copy 6 (by decide)
  · exact copy 7 (by decide)
  · change FingerTree.Code.read W i 8=some (ptr (lastAddr Y))
    rw [←reverseLast]
    exact now.chain.backward.1

end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
