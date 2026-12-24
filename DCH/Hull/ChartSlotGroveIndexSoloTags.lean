module

public import DCH.Hull.ChartSlotGroveIndexSoloLevels
import Mathlib.Tactic

/-! Retain nil tags on the six private headers of the terminal pair. -/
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

open Grove.Prepare.Operand.Index (Anchors)
variable (index : Grove.Prepare.Operand.Index.Indexed fork) (safe : Descent.Protected K fork.privateRows x.addr 2)

include snd safe index in
theorem Second.cacheField (hi : i∈fork.privateRows)
    (f : Fin 9) (hf : f=0 ∨ f=2)
    (off : i∉(q_).es.map Item.addr ∨ f≠2) :
    FingerTree.Code.read W i f=FingerTree.Code.read K i f := by
  obtain ⟨_,sent⟩ := res.issued.old
  have live := fork.owned_live _ (fork.private_ hi)
  have neq (j) (hj : j∈[root,child,leaf]) : i≠j := by
    intro eq;subst j
    exact (List.mem_append.mp hi).elim (node_off index hj).1 (node_off index hj).2
  have early := sent.protected_ safe i hi f (by omega)
  have lo := res.result.heap.same _ (res.issued.same.symm ▸ live) f (.inr (by omega)) off
  have mid := ok.patch.same i f (by omega) (by omega) (by omega)
    (.inl (neq _ (by simp))) (.inr (by omega))
  have late := snd.body.more (Second.middle outside ok live) f
    ⟨by omega,by omega,by omega,.inr (neq _ (by simp))⟩
  exact late.trans (mid.trans (lo.trans early))

include snd safe index in
theorem Second.botZeros (hi : i∈[fork.fork.childDir,(lc_).l,(lc_).r]) :
    Wire.word W i 0=some .nil := by
  have hid : i∈fork.privateRows := List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ hi))
  exact (snd.cacheField outside index safe hid 0 (by decide) (.inr (by decide))).trans
    (index.lower_zero i hi)

include snd safe index in
theorem Second.topZeros (hi : i∈[fork.fork.topDir,(uc_).l,(uc_).r]) :
    Wire.word W i 0=some .nil := by
  have hid : i∈fork.privateRows := List.mem_append_right _
    (List.mem_append_left _ (List.mem_append_left _ hi))
  exact (snd.cacheField outside index safe hid 0 (by decide) (.inr (by decide))).trans
    (index.upper_zero i hi)

include snd safe index in
theorem Second.botNil : Wire.word W fork.fork.childDir 2=some .nil := by
  have hid : fork.fork.childDir∈fork.privateRows := List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))
  refine (snd.cacheField outside index safe hid 2 (by decide) (.inl ?_)).trans index.lower_empty
  intro hit
  obtain ⟨e,he,eq⟩ := List.mem_map.mp hit
  exact (fork.lower_ready.privateHeaders e he).2.2 eq

include snd safe index in
theorem Second.topNil : Wire.word W fork.fork.topDir 2=some .nil := by
  have hid : fork.fork.topDir∈(uc_).rows :=
    List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  refine (snd.cacheField outside index safe (List.mem_append_right _ hid) 2
    (by decide) (.inl ?_)).trans index.upper_empty
  exact fun hit => fork.fork.cacheSeparate (List.mem_append_right _ hit) hid

end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
