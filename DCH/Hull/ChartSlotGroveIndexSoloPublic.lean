module

public import DCH.Hull.ChartSlotGroveIndexSoloCopy
import Mathlib.Tactic

/-! Reconstruct all public locators, operand tags and surviving downward pointers. -/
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

include snd single in

theorem Second.low_hull :
    JoinVisibility.HullList d W (left_∪right_) below_ := by
  rw [erase_pair single outside]
  exact ⟨(snd.lower outside).chain.cells,ok.body.points,ok.body.handles⟩

include snd in
theorem Second.botPub : ∀v∈below_,
    Wire.Published W v.point child v.addr (locate (q_).survivors v.point) fork.fork.childDir := by
  intro v hv
  have seen : v.point∈(q_).output.visible := by
    rw [(q_).shown]
    change v.point∈UpperChain all_
    rw [←ok.body.points]
    exact List.mem_map_of_mem hv
  apply published (snd.carry outside) (snd.lowerDir outside) seen
  rw [Model.stable (initial res.issued outside) ((q_).shown ▸ seen)]
  exact (snd.below outside hv).handle

include snd src pt in
theorem Second.topPub : ∀v∈above_,
    Wire.Published W v.point root v.addr (locate (postTable W L R zs) v.point) fork.fork.topDir := by
  intro v hv
  have seen : v.point∈(Upper.side all_).visible := by
    rw [Upper.visible,←(snd.order outside pt).2]
    exact List.mem_map_of_mem hv
  exact published (snd.updated outside src pt).1 (snd.upperDir outside).1 seen
    (snd.links outside src pt _ hv).handle

open Grove.Prepare.Operand (Below)
open Grove.Prepare.Operand.Index (Operands)

include snd src single pt in
theorem Second.lowerMatch (apart : Disjoint S T)
    (shape : Operands d left_ right_ bot_ peer_) :
    ∀v∈below_,Wire.Matched W (Wire.pair bot_ peer_) v ∧ Wire.word W v.addr 2=some (.ptr child) := by
  have down : Below W bot_ peer_ below_ := by
    intro v hv
    have link := snd.recover outside src single pt hv
    refine ⟨!side,?_⟩
    have eq : Wire.pair bot_ peer_ (!side)=Wire.pair A B (!side) := by cases side <;> rfl
    rw [eq]
    exact link
  exact shape.matched (cache:=snd.botCache outside single)
    (Disjoint.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _) apart)
    down (snd.botPub outside) (fun _ h => (snd.below outside h).parent)

include snd src single pt in
theorem Second.upperMatch :
    ∀v∈above_,Wire.Matched W (Wire.pair below_ []) v ∧ Wire.word W v.addr 2=some (.ptr root) := by
  have down : Below W below_ [] above_ := by
    intro v hv
    exact ⟨false,(snd.links outside src pt _ hv).down⟩
  exact (Operands.top (snd.low_hull outside single)).matched
    (cache:=snd.topCache outside src single pt) (Finset.disjoint_empty_right _)
    down (snd.topPub outside src pt) (fun _ h => (snd.links outside src pt _ h).parent)

end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
