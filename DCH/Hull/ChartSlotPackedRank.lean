module

public import DCH.Hull.ChartSlotRankNames
import Mathlib.Tactic

/-! All rank allocations, pointer edits and the selected payload write share the packed primary heap. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}

theorem packed_schedule (v : Tagged hs hp j) (p : Point) (big room fresh_) (s : Host 24)
    (start : Start s w frame H mate)
    (state : Blocks.State v db ids (slotBank (window s H) m) m) (old : Over m H) :
    let b := (v.add p big room fresh_).ret
    ∃t y K next k e js r,(compile schedule).Runs s t (1505*(j+1)+49) (s.size+4) ∧
      Start t y frame K next ∧ Kept H w mate K y next ∧ FrameChange m k H K ∧ Shield H K ∧
      Committed v b db e js m k r (s.reg ∘ reg) (t.reg ∘ reg) := by
  obtain ⟨u,z,e,js,r,run,heap,protect,post⟩ := schedule_runs v p big room fresh_ (window s H) state old
  obtain ⟨t,y,g,K,next,go,rec_⟩ := translated growing_schedule run start.ready start.data
  have now := opened_out run start.ready growing_schedule
  have end_ := renamed_opened (a:=u) now rec_.image
  have eq : t.reg ∘ reg=HeapFrame.row g u.reg := funext rec_.heap.ports
  have emb := (image_ranks heap.tracks rec_.image).1
  refine ⟨t,y,K,next,imageRanks g z K,mapTable g e,js.map g,r,?_,⟨?_,?_⟩,rec_.retains,
    heap.transferred rec_.image start.ready.1 rec_.held,protect.transfer rec_.image start.ready.1 rec_.held,?_⟩
  · rw [compile,defer_eq growing_schedule];exact go.mono (by omega) (by omega)
  · rw [eq];exact end_
  · rw [eq];exact rec_.heap
  · rw [eq];exact post.map emb state old start.ready rec_.held

variable {k : Rows 6} {K : Rows 9}

theorem FrameChange.spare_extends (held : FrameChange m k H K) :
    Extends (spare H m) (spare K k) := by
  intro i row rd
  have hit : i∈(spare H m).keys := Finmap.mem_of_lookup_eq_some rd
  rw [spare,trim_keys] at hit
  obtain ⟨live,off⟩ := Finset.mem_sdiff.mp (Finset.mem_inter.mp hit).2
  obtain ⟨miss,same⟩ := held.away i live off
  rw [spare_lookup _ _ (show i∉m from off)] at rd
  rw [spare_lookup _ _ miss,same];exact rd

theorem spare_subheap (H : Rows 9) (m : Rows 6) : Extends (spare H m) H := by
  intro i row rd
  have hit : i∈(spare H m).keys := Finmap.mem_of_lookup_eq_some rd
  rw [spare,trim_keys] at hit
  rw [spare_lookup _ _ (show i∉m from (Finset.mem_sdiff.mp (Finset.mem_inter.mp hit).2).2)] at rd
  exact rd

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
