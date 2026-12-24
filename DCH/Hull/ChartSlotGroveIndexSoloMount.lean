module

public import DCH.Hull.ChartSlotGroveIndexSoloImage
import Mathlib.Tactic

/-! Mount both new caches on the exact terminal frame while excluding all newly allocated records. -/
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

open Grove.Prepare.Operand.Index (Operands slice slice_keys slice_more)
open JoinDelete.Physical.JoinFork (extends_mem)

include snd src single pt in
theorem Second.mounted (index : Grove.Prepare.Operand.Index.Indexed fork) (shape : Operands d left_ right_ bot_ peer_)
    (apart : Disjoint S T) (safe : Descent.Protected K fork.privateRows x.addr 2) :
    ∃q : Mounted (slice W H W) W d left_ right_ bot_ peer_ l r child leaf root,
      Grove.Prepare.Operand.Index.Indexed q ∧ (∀i∈q.fork.ownedRows,i∈K.keys → i∈fork.issued.ownedRows) := by
  let im := snd.image outside src single pt index shape apart
  have free (i) (hi : i∈im.ownedRows) : i∉(slice W H W).keys := by
    intro mem
    obtain ⟨live,old|⟨a,xx⟩⟩ := slice_keys.mp mem
    · have member := old live
      exact fork.fresh_ i (snd.imageOld outside src single pt index shape apart hi
        (extends_mem fork.extends_ member)) member
    exact snd.imageAddress outside src single pt index shape apart safe hi _ xx
  refine ⟨⟨H,W,im,slice_more W H W,free,fun _ _ => rfl,fun _ _ _ u v => ⟨u,v⟩⟩,?_,?_⟩
  · exact ⟨snd.anchors outside index safe,fun _ h => snd.botZeros outside index safe h,
      fun _ h => snd.topZeros outside index safe h,snd.botNil outside index safe,
      snd.topNil outside index safe⟩
  exact fun _ hi old => snd.imageOld outside src single pt index shape apart hi old

end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
