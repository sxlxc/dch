module

public import DCH.Hull.ChartSlotGroveIndexSoloTags
import Mathlib.Tactic

/-! Every lower private source still points to its own public sibling through field seven. -/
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
theorem Second.cacheAnchor (hi : i∈(lc_).rows) :
    Wire.word W i 7=Wire.word K i 7 := by
  obtain ⟨_,sent⟩ := res.issued.old
  have live := fork.lower_live hi
  have current : i∈J.keys := res.issued.same.symm ▸ live
  have ne (j) (hj : j∈[root,child,leaf]) : i≠j :=
    fun eq => (node_off index hj).1 (eq ▸ hi)
  have fresh : i∉xs.map Cell.addr := by
    intro hit
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hit
    exact ok.fresh _ hv current
  have old := fork.fork.cacheApart (List.mem_append_left _ hi)
  rw [List.map_append] at old
  have lo : i∉Upper.scope child (pre++y::post) := by
    rw [←ok.split_]
    exact fun h => (List.mem_cons.mp h).elim (ne _ (by simp)) fun m => old (List.mem_append_left _ m)
  have up : i∉Upper.footprint root (uc_).l (P++x::Q) (L++z::R) := by
    rw [←snd.active,←snd.private_]
    intro hit
    rcases List.mem_append.mp hit with pub|priv
    · exact (List.mem_cons.mp pub).elim (ne _ (by simp)) fun m => old (List.mem_append_right _ m)
    apply fork.fork.cacheSeparate hi
    rcases List.mem_cons.mp priv with eq|mem
    · exact List.mem_append_left _ (List.mem_append_left _ (.tail _ (List.mem_cons.mpr (.inl eq))))
    exact List.mem_append_left _ (List.mem_append_right _
      (by rw [addresses,List.map_append];exact List.mem_append_left _ mem))
  exact (snd.body.hist i up (Second.middle outside ok live) 7).trans
    ((ok.patch.away _ lo fresh 7).trans ((res.result.heap.same _ current 7
      (.inr (by decide)) (.inr (by decide))).trans
      (sent.protected_ safe _ (List.mem_append_left _ hi) 7 (by decide))))

include snd safe index in
theorem Second.anchors : Anchors W (q_).outA (q_).outB bot_ peer_ := by
  intro e x hx
  change x∈Wire.pair (if side then (lc_).a else []) (if side then [] else (lc_).b) e at hx
  have old : x∈Wire.pair (lc_).a (lc_).b e := by
    cases side <;> cases e <;> simp [Wire.pair] at hx ⊢ <;> exact hx
  obtain ⟨y,hy,pt,rd⟩ := index.current e x old
  have part : x∈(lc_).a++(lc_).b := by
    cases e
    · exact List.mem_append_left _ old
    · exact List.mem_append_right _ old
  refine ⟨y,?_,pt,(snd.cacheAnchor outside index safe
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem part)))).trans rd⟩
  cases side <;> cases e <;> simp [Wire.pair] at hx hy ⊢ <;> exact hy

end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
