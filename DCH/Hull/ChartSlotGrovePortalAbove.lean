module

public import DCH.Hull.ChartSlotGrovePortalBelow
import Mathlib.Tactic

/-! For retained upper occurrences use the extractor's locator stability. New extractor occurrences and their names come from the two measured allocations. -/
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


open Grove.Prepare (Agrees)
variable {N : Rows 9}
variable (frame : Agrees (fun i => i∈W.keys ∧ Needed fork i) W N)

theorem Second.upper_slot (snd : Second outside ok b U V W P Q L R z zs)
    (src : Children H d S T l r A B) (pt : x.point=p)
    {v : Cell} (hv : v∈P++Upper.above zs++Q) :
    Needed fork v.addr ∧ Needed fork (locate (postTable W L R zs) v.point) := by
  have more : K.keys⊆M.keys := by
    intro i hi
    rw [ok.patch.keys]
    exact res.result.heap.live (res.issued.same.symm ▸ hi)
  rcases Grove.Prepare.old_or_report snd.active hv with mem|new_
  · have vis : v.point∈(Upper.side (if side then S else T)).visible := by
      rw [Upper.visible,←(snd.order outside pt).2]
      exact List.mem_map_of_mem hv
    have before : v.point∈(Upper.side (S∪T)).visible := by
      rw [Upper.visible,←fork.fork.upperHull.points];exact List.mem_map_of_mem mem
    have actual : locate (postTable W L R zs) v.point=locate fork.fork.upperCache.entries v.point :=
      (snd.updated outside src pt).2.2 _ before vis
    obtain ⟨e,he,_,eq⟩ := Wire.handle_mem fork.upper_ready
      (upperVertices_subset _ (mem_upperChain.mp before))
    rw [actual,eq]
    exact ⟨Needed.old (fork.upper (List.mem_map_of_mem mem)),
      Needed.old (fork.private_ (List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem he))))⟩
  obtain ⟨h,hh,rfl⟩ := List.mem_map.mp new_
  have tag := snd.body.created (snd.former outside) hh
  have alive : h.source∈L++Upper.aside zs++R :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hh))
  have loc : locate (postTable W L R zs) h.top.point=h.loc :=
    Upper.addr_eq (x:=h.source) (snd.updated outside src pt).1 alive tag
  rw [loc]
  have fresh := snd.body.made.fresh h hh
  exact ⟨Needed.extra (fun old => fresh.1 (more old)),Needed.extra (fun old => fresh.2.2 (more old))⟩

end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
