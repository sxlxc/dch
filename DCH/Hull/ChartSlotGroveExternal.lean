module

public import DCH.Hull.ChartSlotSoloSubframe
import Mathlib.Tactic

/-! Post-cut records outside both merger caches and output lists survive the publication walks. This includes parent pairs allocated after the pair being edited. -/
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

theorem external_header {i} (fork : Mounted H K d S T A B l r child leaf root)
    (new_ : i∉fork.issued.ownedRows)
    {X : List Cell} (low : X=fork.fork.lower ∨ X=fork.fork.upper)
    {node} (header : node∈[root,child,leaf]) :
    i∉Upper.scope node X := by
  intro hit
  rcases List.mem_cons.mp hit with eq | cell
  · exact new_ (fork.header (eq.symm ▸ header))
  rcases low with rfl|rfl
  · exact new_ (fork.lower cell)
  exact new_ (fork.upper cell)

theorem Second.external (snd : Second outside ok b U V W P Q L R z zs)
    (i) (hi : i∈K.keys) (new_ : i∉fork.issued.ownedRows) (f) : FingerTree.Code.read W i f=FingerTree.Code.read J i f := by
  have inJ : i∈J.keys := by
    rw [res.issued.same];exact hi
  have inM : i∈M.keys := by
    rw [ok.patch.keys];exact res.result.heap.live inJ
  have inv : i∉Upper.footprint root fork.fork.upperCache.l (P++x::Q) (L++z::R) := by
    rw [←snd.active,←snd.private_]
    intro mem
    rcases List.mem_append.mp mem with top|left
    · exact external_header fork new_ (.inr rfl) List.mem_cons_self top
    refine new_ (fork.private_ (List.mem_append_right _ ?_))
    rcases List.mem_cons.mp left with eq|hit
    · exact List.mem_append_left _ (List.mem_append_left _ (.tail _ (List.mem_cons.mpr (.inl eq))))
    exact List.mem_append_left _ (List.mem_append_right _
      (by rw [addresses,List.map_append];exact List.mem_append_left _ hit))
  have lo : i∉Upper.scope child (pre++y::post) :=
    external_header fork new_ (.inl ok.split_.symm) (.tail _ List.mem_cons_self)
  have off : i∉xs.map Cell.addr := by
    intro hit
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hit
    exact ok.fresh v hv inJ
  have private_ := fun (h : i∈fork.fork.lowerCache.rows) => new_ (fork.private_ (List.mem_append_left _ h))
  have sep : i≠(model res.issued outside).clear := by
    intro eq
    have head := (model res.issued outside).clear_mem
    apply private_
    exact List.mem_append_left _ (List.mem_append_left _ (eq.symm ▸ head))
  have tag : i∉(model res.issued outside).es.map Item.addr :=
    fun h => private_ (List.mem_append_right _ h)
  exact (snd.body.hist i inv inM f).trans ((ok.patch.away i lo off f).trans
    (res.result.heap.same _ inJ f (.inl sep) (.inl tag)))


end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
