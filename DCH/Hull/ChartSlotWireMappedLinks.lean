module

public import DCH.Hull.ChartSlotWireMappedJoin
import Mathlib.Tactic

/-! The downward links and public locator identify the same point under the allocator's address injection. -/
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

variable {handle slot : ℕ}

theorem names_published (emb : Embeds g ∅ H K)
    (old : Published H p node slot handle dir) :
    Published K p (g node) (g slot) (g handle) (g dir) := by
  obtain ⟨b,ptr,xx,yy⟩ := old.name
  exact ⟨renamed_read emb old.handleAt,renamed_read emb old.directory,renamed_read emb old.parent,
    renamed_read emb old.marked,g b,renamed_read emb ptr,renamed_read emb xx,renamed_read emb yy⟩

theorem names_location (emb : Embeds g ∅ H K) (cache : SourcesAt H I dir)
    (old : Published H p node slot (locate cache.entries p) dir)
    (hit : p∈I.visible) :
    Published K p (g node) (g slot) (locate (cache.entries.map (mapped g)) p) (g dir) := by
  have src := upperVertices_subset _ (mem_upperChain.mp hit)
  have either : ∃s,p∈I.side s := by
    change p∈I.left.toFinset∪I.right.toFinset at src
    exact (Finset.mem_union.mp src).elim
      (fun h => ⟨false,List.mem_toFinset.mp h⟩) (fun h => ⟨true,List.mem_toFinset.mp h⟩)
  obtain ⟨s,hs⟩ := either
  obtain ⟨v,hv,pt⟩ := cache.ready.find hs
  obtain ⟨e,he,_,value,_⟩ := cache.ready.members hv
  have eq := mapped_mem g cache.ready.points he
  rw [←value,pt] at eq
  rw [eq]
  exact names_published emb old

theorem names_match (emb : Embeds g ∅ H K) {node} (old : ∀y∈Y,
    Matched H (pair A B) y ∧ word H y.addr 2=some (.ptr node)) :
    ∀y∈Y.map (moved g),Matched K (pair (A.map (moved g)) (B.map (moved g))) y ∧
      word K y.addr 2=some (.ptr (g node)) := by
  intro y hy
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
  obtain ⟨⟨s,⟨i,tag,here,there,cond⟩,x,hx,pt,rd⟩,top⟩ := old _ hz
  have eq : HeapFrame.word g tag=.nil ↔ tag=.nil := by cases tag <;> simp [HeapFrame.word]
  refine ⟨⟨s,⟨g i,HeapFrame.word g tag,renamed_read emb here,renamed_read emb there,eq.trans cond⟩,
    moved g x,?_,pt,renamed_read emb rd⟩,renamed_read emb top⟩
  cases s <;> exact List.mem_map_of_mem hx


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
