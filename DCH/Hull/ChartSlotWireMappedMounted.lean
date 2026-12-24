module

public import DCH.Hull.ChartSlotWireMappedOld
import Mathlib.Tactic

/-! The exact joined pair returned by the native run supplies a resident pair on the caller's packed heap. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical (Extends)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (setField set_keys set_read Thread)
open scoped Classical


variable {H K J : Rows 9} {s t u : Machine} {L R A B X Y Z : List Vertex}
  {x y : Vertex} {d : JoinDelete.Physical.Directory} {i j k n : ℕ} {side : Bool}

open Descent (Protected)
open Merger.Physical (Cell)
variable {S T : Finset Point} {l r child leaf root dir : ℕ}
  {base node : ℕ} {rows : List ℕ}


open Merger.Physical.SharedHandle
open Merger.Physical.SharedHandle.Alignment
open Merger.Physical.SharedHandle.Creation (headers markWord)
open Lift (moved renamed_read renamed_thread)
variable {g : Names} {es : List Item} {I : Merger.Inputs} {p : Point}
  {regs : FingerTree.Code.Registers}

variable {w v : Word} {U : Rows 9}

theorem renamed_extension (old : Embeds g ∅ H U) (emb : Embeds g ∅ J K)
    (more : Extends H J) : Extends U K := by
  intro i z rd
  have hi : i∈U.keys := Finmap.mem_of_lookup_eq_some rd
  rw [old.keys] at hi
  rcases Finset.mem_union.mp hi with emp|m
  · simp at emp
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp m
  obtain ⟨c,hit⟩ := Finmap.mem_iff.mp ha
  rw [old.localRow _ _ hit] at rd
  exact (emb.localRow _ _ (more _ _ hit)).trans rd

noncomputable def Wired.renamed (q : Wired H J d S T A B l r child leaf root)
    (old : Embeds g ∅ H U) (emb : Embeds g ∅ J K) :
    Mounted U K (Lift.directory g d) S T (A.map (moved g)) (B.map (moved g))
      (g l) (g r) (g child) (g leaf) (g root) := by
  refine ⟨U,K,q.image.rename old emb,renamed_extension old emb q.extends_,?_,
    fun _ _ => rfl,fun _ _ _ x y => ⟨x,y⟩⟩
  rw [Image.rename_rows]
  intro i hi
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
  exact names_fresh old (q.owned_fresh _ hv)

noncomputable def Mounted.change (q : Mounted H K d S T A B l r child leaf root)
    {e : JoinDelete.Physical.Directory}
    (same : ∀p∈UpperChain (S∪T),e.base p=d.base p) :
    Mounted H K e S T A B l r child leaf root :=
  ⟨q.before,q.after_,q.issued.change same,q.extends_,q.fresh_,q.read,q.coords⟩

theorem two_packed (left : Root d H S w) (right : Root d H T v)
    (q : Wired H J d S T left.cells right.cells left.node right.node child leaf root)
    (emb : Embeds g ∅ J K) (closed : Lift.Closed H) (fixed : ∀i∈H.keys,g i=i) :
    Nonempty (Mounted H K d S T left.cells right.cells left.node right.node
      (g child) (g leaf) (g root)) := by
  have s := q.renamed (untouched_names closed fixed) emb
  have ln := Merger.Physical.SharedHandle.Retained.read_live left.count
  have rn := Merger.Physical.SharedHandle.Retained.read_live right.count
  rw [untouched_cells left.thread.cells fixed,untouched_cells right.thread.cells fixed,
    fixed _ ln,fixed _ rn] at s
  exact ⟨s.change (fun p hp => (Lift.common left right fixed _ hp).symm)⟩


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
