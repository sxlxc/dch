module

public import DCH.Hull.ChartSlotGroveExternal
import Mathlib.Tactic

/-! The terminal repairs preserve the reserved header of the empty extractor. -/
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
  (outside : p∉(if side then S else T))
variable {G M : Rows 9} {t u : Descent.Machine} {pre post xs : List Cell}
  {res : Replaced fork x p side outside J a G t}
open Merger.Physical.SharedHandle.Retained (read_live)
variable {b : Descent.Machine} {U V W : Rows 9} {P Q L R : List Cell}
  {z : Cell} {zs : List Upper.Promotion} {ok : Resident outside res pre post xs y u M}

theorem Second.leaf_untouched (snd : Second outside ok b U V W P Q L R z zs)
    (apart : leaf∉fork.fork.lowerCache.rows++fork.fork.upperCache.rows) (f) : FingerTree.Code.read W leaf f=FingerTree.Code.read J leaf f := by
  have hi : leaf∈K.keys := Finmap.mem_of_lookup_eq_some fork.extractor.header
  have uniq := fork.fork.ownsNodes.1
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at uniq
  have avoid := fork.fork.headerApart (show leaf∈[root,child,leaf] by simp)
  rw [List.map_append,List.mem_append] at avoid
  have avoid := not_or.mp avoid
  have inJ : leaf∈J.keys := by
    rw [res.issued.same];exact hi
  have inM : leaf∈M.keys := by
    rw [ok.patch.keys];exact res.result.heap.live inJ
  have inv : leaf∉Upper.footprint root fork.fork.upperCache.l (P++x::Q) (L++z::R) := by
    rw [←snd.active,←snd.private_]
    intro mem
    rcases List.mem_append.mp mem with top|left
    · exact (List.mem_cons.mp top).elim (Ne.symm uniq.1.2) avoid.2
    refine apart (List.mem_append_right _ ?_)
    rcases List.mem_cons.mp left with eq|hit
    · exact List.mem_append_left _ (List.mem_append_left _ (.tail _ (List.mem_cons.mpr (.inl eq))))
    exact List.mem_append_left _ (List.mem_append_right _
      (by rw [addresses,List.map_append];exact List.mem_append_left _ hit))
  have lo : leaf∉Upper.scope child (pre++y::post) :=
    by
    rw [←ok.split_]
    exact fun h => (List.mem_cons.mp h).elim (Ne.symm uniq.2.1) avoid.1
  have off : leaf∉xs.map Cell.addr := by
    intro hit
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hit
    exact ok.fresh v hv inJ
  have private_ := fun (h : leaf∈fork.fork.lowerCache.rows) => apart (List.mem_append_left _ h)
  have sep : leaf≠(model res.issued outside).clear := by
    intro eq
    have head := (model res.issued outside).clear_mem
    apply private_
    have move {i j : ℕ} {xs : List ℕ} (h : i=j) (m : j∈xs) : i∈xs := h.symm ▸ m
    exact List.mem_append_left _ (List.mem_append_left _ (move eq head))
  have tag : leaf∉(model res.issued outside).es.map Item.addr :=
    fun h => private_ (List.mem_append_right _ h)
  exact (snd.body.hist leaf inv inM f).trans ((ok.patch.away leaf lo off f).trans
    (res.result.heap.same _ inJ f (.inl sep) (.inl tag)))


end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
