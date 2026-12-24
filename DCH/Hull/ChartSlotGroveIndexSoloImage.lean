module

public import DCH.Hull.ChartSlotGroveIndexSoloAnchors
import Mathlib.Tactic

/-! Recover the exact terminal merger image, its surviving addresses and allocation witnesses. -/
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

open Grove.Prepare.Operand.Index (Operands)

variable (index : Grove.Prepare.Operand.Index.Indexed fork) (operands_ : Operands d (S.erase p) (T.erase p) (if side then A else []) (if side then [] else B))
    (apart : Disjoint S T)

set_option maxHeartbeats 950000 in
noncomputable def Second.image :
    Wire.Image H W d left_ right_ bot_ peer_ l r child leaf root :=
  ⟨fork.fork.childDir,fork.fork.topDir,below_,above_,
    snd.level outside index (by simp) fork.lowerLevel (snd.lower outside),
    snd.level outside index (by simp) fork.parent snd.body.counted,snd.empty outside index,
    snd.low_hull outside single,by rw [erase_pair single outside];exact snd.hull outside src pt,
    snd.botCache outside single,snd.topCache outside src single pt,
    ⟨fork.fork.ownsNodes.1,fun i hi => fork.fresh_ _ (fork.header hi)⟩,
    snd.levelApart outside,snd.publicApart outside,snd.privateApart outside src single pt,
    snd.cacheApart outside src single pt,Second.botCopy (res:=res) outside src,
    snd.topCopy outside pt,snd.lowerMatch outside src single pt apart operands_,
    snd.upperMatch outside src single pt,snd.botPub outside,snd.topPub outside src pt⟩

theorem Second.imageOld (hi : i∈(snd.image outside src single pt index operands_ apart).ownedRows)
    (old : i∈K.keys) : i∈fork.issued.ownedRows := by
  rcases List.mem_append.mp hi with one|pub
  · rcases List.mem_append.mp one with hdr|priv
    · exact fork.header hdr
    exact fork.private_ (snd.oldPrivate outside src single pt priv old)
  exact List.mem_append_right _ (snd.oldPublic outside pub old)

open Grove.Prepare.Operand.Index (Address address_of_nil address_of_ptr cache_address)

variable (safe : Descent.Protected K fork.privateRows x.addr 2)

include safe in
theorem Second.imageAddress (hi : i∈(snd.image outside src single pt index operands_ apart).ownedRows) :
    Address W i := by
  let im := snd.image outside src single pt index operands_ apart
  rcases List.mem_append.mp hi with one|pub
  · rcases List.mem_append.mp one with hdr|priv
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hdr
      rcases hdr with rfl|rfl|rfl
      · exact address_of_ptr (b:=im.topDir) (Option.map_eq_some_iff.mpr ⟨_,im.parent.data,rfl⟩)
      · exact address_of_ptr (b:=im.childDir) (Option.map_eq_some_iff.mpr ⟨_,im.lowerLevel.data,rfl⟩)
      exact address_of_nil (Option.map_eq_some_iff.mpr ⟨_,im.extractor.header,rfl⟩)
    rcases List.mem_append.mp priv with low|high
    · exact cache_address im.lowerCache (fun _ h => snd.botZeros outside index safe h) low
    exact cache_address im.upperCache (fun _ h => snd.topZeros outside index safe h) high
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp pub
  rcases List.mem_append.mp hv with lo|up
  · exact address_of_ptr (Merger.Physical.SourceSplice.Chain.hasPayload im.lowerLevel.level.cells lo).1
  exact address_of_ptr (Merger.Physical.SourceSplice.Chain.hasPayload im.parent.level.cells up).1

end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
