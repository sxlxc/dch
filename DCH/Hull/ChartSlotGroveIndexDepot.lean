module

public import DCH.Hull.ChartSlotGroveIndexResolve
import Mathlib.Tactic

/-! The exact private frame of a repaired cache includes its source anchors, all live locators, and the three header rows. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
open PointerMachine HeapFrame Kinetic JoinDelete.Physical
open Merger.Physical (Extends head)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read Links nextAt build_chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SharedHandle (base_copy)
open Merger.Physical.SharedHandle.Retained (read_live)
open Wire (pair Vertex)
open scoped Classical

variable {H J K : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {A B X Y : List Vertex} {S T : Finset Point}
  {x y : Vertex} {lo hi : Word} {s t : Store 16 9} {p : Point}

open Merger.Physical (Base)
open Merger.Physical.SharedHandle.Alignment (addresses)
open JoinDelete.Physical.ForkPath.Borrowed
variable {I : Merger.Inputs} {loc : Point → ℕ} {dir ll rr : ℕ}
  {P Q : List Vertex}

/-- Physical addresses needed by a cache after its returned interval has
been detached. Shared point payloads are read through coordinate fields. -/
def Internal (dir ll rr : ℕ) (P Q : List Vertex) (I : Merger.Inputs) (loc : Point → ℕ)
    (i : ℕ) :=
  i∈[dir,ll,rr] ∨ i∈addresses P Q ∨ ∃q∈I.points,loc q=i

theorem map_points {p : Point} (state : Compact.Stored d dir ll rr P Q I loc H) :
    p∈(P++Q).map Merger.Physical.Cell.point ↔ p∈I.points := by
  obtain ⟨_,idx⟩ := state.1.index
  rw [List.map_append,idx.left,idx.right,List.mem_append]
  exact ((Finset.mem_union).trans (or_congr List.mem_toFinset List.mem_toFinset)).symm

theorem cache_live (state : Compact.Stored d dir ll rr P Q I loc H)
    (own : Internal dir ll rr P Q I loc i) : i∈H.keys := by
  obtain ⟨_,idx⟩ := state.1.index
  rcases own with hdr|cells|⟨q,mem,rfl⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hdr
    rcases hdr with rfl|rfl|rfl
    · exact read_live idx.roots.leftHeader
    · exact read_live idx.roots.leftSource.forward.1
    · exact read_live idx.roots.rightSource.forward.1
  · rw [addresses,List.map_append,List.mem_append] at cells
    exact cells.elim (idx.roots.leftSource.cells.live i) (idx.roots.rightSource.cells.live i)
  exact read_live (idx.refs q ((map_points state).mpr mem)).2.2.1

theorem coordinate_frame {c : Vertex} (old : Base H c) (new_ : Base K c) (f : Fin 9)
    (hf : f=0 ∨ f=1) : Wire.word K c.base f=Wire.word H c.base f := by
  obtain ⟨r,a,x,y⟩ := old
  obtain ⟨t,b,u,v⟩ := new_
  rcases hf with rfl|rfl <;> simp [Wire.word,FingerTree.Code.read,a,b,x,y,u,v]

theorem stored_copy (state : Compact.Stored d dir ll rr P Q I loc H)
    (frame : ∀i,Internal dir ll rr P Q I loc i → ∀f,Wire.word K i f=Wire.word H i f)
    (coords : ∀c,Base H c → Base K c) :
    Compact.Stored d dir ll rr P Q I loc K := by
  obtain ⟨reg,a⟩ := state.1.index
  have pending : Merger.Physical.TwoSource.Staged ⟨reg,H⟩ I dir ll rr P Q loc I.visible :=
    ⟨a.legal,a.roots,a.directory,a.left,a.right,a.unique,a.reserved,a.uniqueHandle,a.separate,
      a.privateHeaders,a.refs,fun _ _ => id⟩
  have bridge {q : Point} (mem : q∈I.points) :=
    frame _ (Or.inr (Or.inr ⟨q,mem,rfl⟩))
  have source : Merger.Physical.PaperReplace.SourceFrame H K dir ll rr P Q loc := by
    refine ⟨fun i hi f _ _ rd => (frame _ (.inl hi) f).trans rd,
      fun c hc f _ _ rd =>
        (frame _ (.inr (.inl (List.mem_map_of_mem hc))) f).trans rd,
      ?_,fun q hq f _ _ rd => (bridge ((map_points state).mp hq) f).trans rd⟩
    intro c hc f hf w rd
    have present : Base H c := (List.mem_append.mp hc).elim
      (fun h => (Merger.Physical.SourceSplice.Chain.hasPayload a.roots.leftSource.cells h).2)
      (fun h => (Merger.Physical.SourceSplice.Chain.hasPayload a.roots.rightSource.cells h).2)
    exact (coordinate_frame present (coords c present) f (by simpa using hf)).trans rd
  have cur := pending
  have b := Merger.Physical.PaperReplace.SourceFrame.staged cur source
  have current {q : Point} (mem : q∈I.visible) := bridge (upperVertices_subset _ (mem_upperChain.mp mem))
  have keep {i} (mem : i∈I.visible.map loc) (f : Fin 9) : Wire.word K i f=Wire.word H i f := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
    exact current hq f
  exact ⟨⟨⟨reg,b.legal,b.roots,b.directory,b.left,b.right,b.shells,b.reserved,b.unique,b.separate,
    b.privateHeaders,b.refs⟩,state.1.bases,
    ⟨state.1.neighbors.forward.copy (fun _ hi => keep hi _),
      state.1.neighbors.backward.copy (fun _ hi => keep (List.mem_reverse.mp hi) _)⟩,
    fun q hq => by
      obtain ⟨mark,read_,correct⟩ := state.1.bridges q hq
      exact ⟨mark,(current hq _).trans read_,correct⟩⟩,
    fun q hq hidden => (bridge hq _).trans (state.2 q hq hidden)⟩

theorem anchors_copy (old : Anchors H P Q A B)
    (frame : ∀i∈addresses P Q,Wire.word K i 7=Wire.word H i 7) :
    Anchors K P Q A B := by
  intro e x hx
  obtain ⟨y,hy,pt,read⟩ := old e x hx
  have mem : x∈P++Q := by
    cases e
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ hx
  exact ⟨y,hy,pt,(frame _ (List.mem_map_of_mem mem)).trans read⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
