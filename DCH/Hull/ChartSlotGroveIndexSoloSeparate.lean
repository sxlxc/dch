module

public import DCH.Hull.ChartSlotGroveIndexSoloRows
import Mathlib.Tactic

/-! Use the allocation receipts of both calls to separate public shells, private directories and locators. -/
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

theorem Second.oldLower (_snd : Second outside ok b U V W P Q L R z zs) (hi : i∈(below_).map Cell.addr) :
    i∈fork.fork.lower.map Cell.addr ∨ i∉K.keys := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
  rcases Grove.Prepare.old_or_report ok.split_ hv with old|new_
  · exact .inl (List.mem_map_of_mem old)
  exact .inr (res.issued.same ▸ ok.fresh _ new_)

include snd in
theorem Second.oldUpper (hi : i∈(above_).map Cell.addr) :
    i∈fork.fork.upper.map Cell.addr ∨ i∈zs.map Upper.Promotion.slot := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
  rcases Grove.Prepare.old_or_report snd.active hv with old|new_
  · exact .inl (List.mem_map_of_mem old)
  right;rw [←Upper.slots];exact List.mem_map_of_mem new_

include snd in
theorem Second.newUpper (hi : i∈zs.map Upper.Promotion.slot) : i∉M.keys := by
  obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hi
  exact (snd.body.made.fresh h hh).1

include snd in
theorem Second.oldPublic (hi : i∈(below_++above_).map Cell.addr) (old : i∈K.keys) :
    i∈(fork.fork.lower++fork.fork.upper).map Cell.addr := by
  rw [List.map_append] at hi ⊢
  rcases List.mem_append.mp hi with low|high
  · exact List.mem_append_left _ ((snd.oldLower outside low).resolve_right (fun h => h old))
  exact List.mem_append_right _ ((snd.oldUpper outside high).resolve_right fun h =>
    snd.newUpper outside h (Second.middle outside ok old))

include snd in
theorem Second.publicApart : [root,child,leaf].Disjoint ((below_++above_).map Cell.addr) := by
  intro i hi mem
  have live := fork.owned_live _ (fork.header hi)
  exact fork.fork.headerApart hi (snd.oldPublic outside mem live)

theorem Second.privateApart :
    ((snd.botCache outside single).rows++(snd.topCache outside src single pt).rows).Disjoint
      ((below_++above_).map Cell.addr) := by
  intro i hi mem
  by_cases old : i∈K.keys
  · have pub := snd.oldPublic outside mem old
    apply fork.fork.cacheApart _ pub
    rcases List.mem_append.mp hi with bot|top
    · exact List.mem_append_left _ (snd.oldBot outside single bot)
    exact List.mem_append_right _ ((snd.oldTop outside src single pt top).resolve_right
      fun h => snd.newTop outside h (Second.middle outside ok old))
  have fresh : i∈zs.map Upper.Promotion.shell++zs.map Upper.Promotion.loc := by
    rcases List.mem_append.mp hi with bot|top
    · exact (old (fork.lower_live (snd.oldBot outside single bot))).elim
    exact (snd.oldTop outside src single pt top).resolve_left fun h => old (fork.upper_live h)
  rw [List.map_append] at mem
  rcases List.mem_append.mp mem with low|top
  · exact snd.newTop outside fresh (ok.patch.thread.cells.live _ low)
  have slot := (snd.oldUpper outside top).resolve_left
    (fun hit => old (fork.owned_live _ (fork.upper hit)))
  exact snd.body.made.apart.1 slot fresh

theorem Second.cacheApart :
    (snd.botCache outside single).rows.Disjoint (snd.topCache outside src single pt).rows := by
  intro i low top
  have prior := snd.oldBot outside single low
  rcases snd.oldTop outside src single pt top with old|fresh
  · exact fork.fork.cacheSeparate prior old
  exact snd.newTop outside fresh (Second.middle outside ok (fork.lower_live prior))

include snd in
theorem Second.levelApart : ((below_).map Cell.addr).Disjoint ((above_).map Cell.addr) := by
  intro i low top
  rcases snd.oldUpper outside top with old|fresh
  · have live := fork.owned_live _ (fork.upper old)
    exact fork.fork.disjointLevels ((snd.oldLower outside low).resolve_right fun h => h live) old
  exact snd.newUpper outside fresh (ok.patch.thread.cells.live _ low)

theorem Second.oldPrivate (hi :
    i∈(snd.botCache outside single).rows++(snd.topCache outside src single pt).rows) (old : i∈K.keys) :
    i∈(lc_).rows++(uc_).rows := by
  rcases List.mem_append.mp hi with low|high
  · exact List.mem_append_left _ (snd.oldBot outside single low)
  exact List.mem_append_right _ ((snd.oldTop outside src single pt high).resolve_right
    fun h => snd.newTop outside h (Second.middle outside ok old))

end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
