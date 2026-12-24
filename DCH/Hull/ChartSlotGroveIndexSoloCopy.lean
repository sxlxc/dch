module

public import DCH.Hull.ChartSlotGroveIndexSoloCaches
import Mathlib.Tactic

/-! The two physical input buffers retain the original base coordinates and match both new operands. -/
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

include src in
theorem low_bases (fork : Mounted H K d S T A B l r child leaf root) :
    ∀x∈fork.fork.lowerCache.a++fork.fork.lowerCache.b,x.base=d.base x.point := by
  apply Grove.same_bases fork.fork.lowerCopy
  · rw [List.map_append,List.map_append,fork.lower_ready.left,fork.lower_ready.right,
      src.left.points,src.right.points];rfl
  · intro x hx
    exact (List.mem_append.mp hx).elim (src.left.handles x) (src.right.handles x)

theorem high_bases (fork : Mounted H K d S T A B l r child leaf root) :
    ∀x∈fork.fork.upperCache.a++fork.fork.upperCache.b,x.base=d.base x.point := by
  refine Grove.same_bases fork.fork.upperCopy ?_ fork.fork.lowerHull.handles
  rw [List.map_append,fork.upper_ready.left,fork.upper_ready.right,fork.fork.lowerHull.points]
  change UpperChain (S∪T)++UpperChain ∅=UpperChain (S∪T)
  rw [Upper.empty,List.append_nil]

include src in
theorem Second.botCopy :
    ((q_).outA++(q_).outB).map Cell.base=(bot_++peer_).map Cell.base := by
  rw [(q_).smaller]
  have eq : (bot_++peer_)=Wire.pair A B (!side) := by cases side <;> simp [Wire.pair]
  rw [eq]
  refine Wire.base_order (fun i hi => low_bases src fork i ((q_).sub.subset hi))
    (peer src side).1.handles ?_
  exact ((q_).others (initial res.issued outside)).trans (peer src side).1.points.symm

include snd pt in
theorem Second.topCopy :
    (priv_++[]).map Cell.base=(below_).map Cell.base := by
  rw [List.append_nil]
  refine Wire.base_order ?_ ok.body.handles ((snd.order outside pt).1.trans ok.body.points.symm)
  intro v hv
  by_cases inside : v∈Upper.aside zs
  · obtain ⟨h,hh,rfl⟩ := List.mem_map.mp inside
    have low : h.child∈xs := snd.body.ordered ▸ List.mem_map_of_mem hh
    exact ok.body.handles h.child (List.mem_append_left _ (List.mem_append_right _ low))
  have hit : v∈fork.fork.upperCache.a := by
    rw [snd.private_]
    simp only [List.mem_append,List.mem_cons] at hv ⊢
    tauto
  exact high_bases fork v (List.mem_append_left _ hit)

end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
