module

public import DCH.Hull.ChartSlotPeelSealPacked
import Mathlib.Tactic

/-! Reserve the extractor rows alongside controller rows through all subsequent edits below the extractor. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
open PointerMachine HeapFrame Parametric Kinetic
open Outer (Block)
open JoinDelete.Physical
open Merger.Physical (Cell head Extends Base)
open Merger.Physical.SourceSplice (Thread Extends.read Chain.hasPayload)
open Merger.Physical.SharedHandle.Retained (read_live)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Fragment Program)
open Lift (Kept)
open Upward (roundPacket Shipment prepaid)
open Cleanup (Bill Issued History)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K : Rows 9} {i j node n : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {ranks : Finset ℕ}
  {A B X Y P Q R : List Cell} {S T L : Finset Point} {p : Point} {x y z : Cell}
  {s t u : Machine} {m k frame : Rows 6} {mate next : ℕ → ℕ}

variable {xs : List (Finset Point)} {work : ℕ}

variable {leaf : ℕ} {bs : List Bill}

open JoinDelete.Physical.JoinFork (extends_mem)
open Lift (trim trim_keys trim_lookup)
variable {pool : Finset ℕ}
namespace Reserved

theorem enlarge (tree : Family hs ranks ∅ d J l node X)
    (more : Extends J K) (away : Disjoint pool J.keys) (hold : pool⊆K.keys) :
    Family hs (ranks∪pool) ∅ d K l node X := by
  induction tree generalizing K with
  | tip live mem _ =>
    refine .tip (live.extend more)
      ⟨mem.unit,mem.small,fun x hx => Extends.read more (mem.bottom x hx),
        ?_,?_,Finset.union_subset (fun _ hi => extends_mem more (mem.controller hi)) hold,
        by simp⟩ (Finset.empty_subset _)
    · intro hi
      exact (Finset.mem_union.mp hi).elim mem.away
        (fun h => Finset.disjoint_left.mp away h (read_live live.count))
    intro x hx hi
    exact (Finset.mem_union.mp hi).elim (mem.detached _ hx)
      (fun h => Finset.disjoint_left.mp away h (read_live (Chain.hasPayload live.thread.cells hx).1))
  | @branch H J _ _ _ _ _ _ _ _ _ _ points size balanced fork _ _ dis live index ih₁ ih₂ =>
    have less := within (fork.extends_.trans more) pool
    have free : Disjoint pool H.keys :=
      Disjoint.mono_right (fun _ hi => extends_mem fork.extends_ hi) away
    have fit : pool⊆(behind H K pool).keys := by
      rw [behind,trim_keys];exact Finset.subset_inter hold Finset.subset_union_right
    exact .branch points size balanced (augment fork more away) (ih₁ less free fit)
      (ih₂ less free fit) dis (live.extend more) index

theorem forget (tree : Family hs (ranks∪pool) ∅ d H l node X) :
    Family hs ranks ∅ d H l node X := by
  induction tree with
  | tip live mem space =>
    refine .tip live ⟨mem.unit,mem.small,mem.bottom,?_,?_,?_,by simp⟩ space
    · exact fun hi => mem.away (Finset.mem_union_left _ hi)
    · exact fun x hx hi => mem.detached _ hx (Finset.mem_union_left _ hi)
    exact Finset.Subset.trans Finset.subset_union_left mem.controller
  | branch pts wt eq fork _ _ sep live idx ih₁ ih₂ =>
    exact .branch pts wt eq fork ih₁ ih₂ sep live idx

def slots (Y : List Cell) := (Y.map Cell.addr).toFinset

theorem apart (fresh : ∀i∈Y.map Cell.addr,i∉H.keys) : Disjoint (slots Y) H.keys :=
  Finset.disjoint_left.mpr fun _ h => fresh _ (List.mem_toFinset.mp h)

theorem kept (copy : Copy J X Y) : slots Y⊆J.keys :=
  fun _ h => copy.chain.live _ (List.mem_toFinset.mp h)
end Reserved

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
