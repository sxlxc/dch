module

public import DCH.Hull.ChartSlotGroveIndexRecovered
import Mathlib.Tactic

/-! Obtain the two reusable private source tables at the bottom of the same return. -/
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

theorem erase_pair (single : (if side then T else S)={p}) (outside : p∉all_) :
    left_∪right_=all_ := by
  cases side
  · change S={p} at single
    rw [single,Finset.erase_eq_of_notMem (show p∉T from outside)];simp
  change T={p} at single
  rw [single,Finset.erase_eq_of_notMem (show p∉S from outside)];simp

theorem model_reply (single : (if side then T else S)={p}) :
    (q_).output=inputsAt false left_ right_ := by
  change inputsAt side ∅ (if side then S else T)=_
  cases side
  · change S={p} at single
    rw [single,Finset.erase_eq_of_notMem (show p∉T from outside)]
    simp
  change T={p} at single
  rw [single,Finset.erase_eq_of_notMem (show p∉S from outside)]
  simp [inputsAt]

theorem hidden_none (q : Model) {z : Point}
    (mem : z∈q.output.points) : z∈q.output.visible := by
  rw [q.shown]
  cases h : q.right <;>
    simpa [Model.after_,Model.output,inputsAt,Merger.Inputs.points,h,Upper.empty] using mem

noncomputable def Second.botCache :
    Wire.SourcesAt W (inputsAt false left_ right_) fork.fork.childDir :=
  ⟨(q_).regs,(q_).l,(q_).r,(q_).outA,(q_).outB,(q_).survivors,
    model_reply (res:=res) outside single ▸ snd.carry outside,
    by rw [←model_reply (res:=res) outside single];exact fun _ h n => (n (hidden_none _ h)).elim⟩

noncomputable def Second.topCache : Wire.SourcesAt W (inputsAt false (left_∪right_) ∅) fork.fork.topDir :=
  ⟨(uc_).regs,(uc_).l,(uc_).r,priv_,[],postTable W L R zs,
    by rw [erase_pair single outside];exact (snd.updated outside src pt).1,
    by
      rw [erase_pair single outside]
      intro w mem off
      exfalso;apply off
      rw [inputsAt_visible,Finset.union_empty]
      simpa [Merger.Inputs.points,inputsAt,Upper.empty] using mem⟩

end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
