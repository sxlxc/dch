module

public import DCH.Hull.ChartSlotGroveIndexSoloPublic
import Mathlib.Tactic

/-! Attribute each private row to the two pre-existing directories or to the precise newly allocated records. -/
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

theorem Second.middle (ok : Resident outside res pre post xs y u M) (hi : i∈K.keys) :
    i∈M.keys := by
  rw [ok.patch.keys]
  exact res.result.heap.live (res.issued.same.symm ▸ hi)

theorem Second.oldBot (hi : i∈(snd.botCache outside single).rows) : i∈(lc_).rows :=
  lower_rows (q_) hi

theorem Second.oldTop (hi : i∈(snd.topCache outside src single pt).rows) :
    i∈(uc_).rows ∨ i∈zs.map Upper.Promotion.shell++zs.map Upper.Promotion.loc := by
  have came (v : Cell) (hv : v∈priv_) :
      v∈L++z::R ∨ ∃h∈zs,v=h.source := by
    by_cases born : v∈Upper.aside zs
    · obtain ⟨h,hh,rfl⟩ := List.mem_map.mp born
      exact .inr ⟨h,hh,rfl⟩
    left
    simp only [List.mem_append,List.mem_cons] at hv ⊢;tauto
  change i∈[fork.fork.topDir,(uc_).l,(uc_).r]++addresses priv_ []++
    (postTable W L R zs).map Item.addr at hi
  rw [addresses,List.append_nil] at hi
  rcases List.mem_append.mp hi with hdr|handle
  · rcases List.mem_append.mp hdr with dir|slot
    · exact .inl (List.mem_append_left _ (List.mem_append_left _ dir))
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp slot
    rcases came v hv with old|⟨h,hh,rfl⟩
    · exact .inl (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem
        (List.mem_append_left _ (snd.private_.symm ▸ old : v∈(uc_).a)))))
    exact .inr (List.mem_append_left _ (List.mem_map_of_mem hh))
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp handle
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
  change Upper.idOf W v∈_ ∨ Upper.idOf W v∈_
  rcases came v hv with old|⟨h,hh,rfl⟩
  · have tag := snd.body.existing (snd.former outside) (snd.safe outside src) old
    rw [Upper.idOf_eq tag]
    obtain ⟨e,he,_,_,loc⟩ := (snd.former outside).members (d:=false) old
    rw [loc]
    exact .inl (List.mem_append_right _ (List.mem_map_of_mem he))
  rw [Upper.idOf_eq (snd.body.created (snd.former outside) hh)]
  exact .inr (List.mem_append_right _ (List.mem_map_of_mem hh))

include snd in
theorem Second.newTop (hi : i∈zs.map Upper.Promotion.shell++zs.map Upper.Promotion.loc) :
    i∉M.keys := by
  rcases List.mem_append.mp hi with source|handle
  · obtain ⟨h,hh,rfl⟩ := List.mem_map.mp source
    exact (snd.body.made.fresh h hh).2.1
  obtain ⟨h,hh,rfl⟩ := List.mem_map.mp handle
  exact (snd.body.made.fresh h hh).2.2

end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
