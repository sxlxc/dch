module

public import DCH.Hull.ChartSlotSoloPaths
import Mathlib.Tactic

/-! The post-cut values of every record that predates the join are preserved throughout the four publication walks. The resulting frame carries arbitrary old vertical paths to the new heap. -/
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

theorem old_header {i} (hi : i∈H.keys) (fork : Mounted H K d S T A B l r child leaf root)
    {X : List Cell} (low : X=fork.fork.lower ∨ X=fork.fork.upper)
    {node} (header : node∈[root,child,leaf]) :
    i∉Upper.scope node X := by
  intro hit
  rcases List.mem_cons.mp hit with eq | cell
  · exact fork.fresh_ i (fork.header (eq.symm ▸ header)) hi
  rcases low with rfl|rfl
  · exact fork.fresh_ _ (fork.lower cell) hi
  exact fork.fresh_ _ (fork.upper cell) hi

theorem Second.framed (snd : Second outside ok b U V W P Q L R z zs)
    (i) (hi : i∈H.keys) (f) : FingerTree.Code.read W i f=FingerTree.Code.read J i f := by
  have inJ : i∈J.keys := by
    rw [res.issued.same];exact JoinDelete.Physical.JoinFork.extends_mem fork.extends_ hi
  have inM : i∈M.keys := by
    rw [ok.patch.keys];exact res.result.heap.live inJ
  have inv : i∉Upper.footprint root fork.fork.upperCache.l (P++x::Q) (L++z::R) := by
    rw [←snd.active,←snd.private_]
    intro mem
    rcases List.mem_append.mp mem with top|left
    · exact old_header hi fork (.inr rfl) List.mem_cons_self top
    refine fork.fresh_ _ (fork.private_ (List.mem_append_right _ ?_)) hi
    rcases List.mem_cons.mp left with eq|hit
    · exact List.mem_append_left _ (List.mem_append_left _ (.tail _ (List.mem_cons.mpr (.inl eq))))
    exact List.mem_append_left _ (List.mem_append_right _
      (by rw [addresses,List.map_append];exact List.mem_append_left _ hit))
  have lo : i∉Upper.scope child (pre++y::post) :=
    old_header hi fork (.inl ok.split_.symm) (.tail _ List.mem_cons_self)
  have off : i∉xs.map Cell.addr := by
    intro hit
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hit
    exact ok.fresh v hv inJ
  have private_ := fun (h : i∈fork.fork.lowerCache.rows) => fork.fresh_ _ (fork.private_ (List.mem_append_left _ h)) hi
  have sep : i≠(model res.issued outside).clear := by
    intro eq
    have head := (model res.issued outside).clear_mem
    apply private_
    exact List.mem_append_left _ (List.mem_append_left _ (eq.symm ▸ head))
  have tag : i∉(model res.issued outside).es.map Item.addr :=
    fun h => private_ (List.mem_append_right _ h)
  exact (snd.body.hist i inv inM f).trans ((ok.patch.away i lo off f).trans
    (res.result.heap.same _ inJ f (.inl sep) (.inl tag)))

theorem Second.keeps (snd : Second outside ok b U V W P Q L R z zs)
    {a i j k} (path : Vertical H a i j k) (ne : a≠d.base p) : Vertical W a i j k := by
  obtain ⟨v,sent⟩ := res.issued.old
  exact copy_path fork.extends_ sent (snd.framed outside) path ne

end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
