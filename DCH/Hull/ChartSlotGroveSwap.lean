module

public import DCH.Hull.ChartSlotGroveNames
import Mathlib.Tactic

/-! Directory changes only need agreement on the points in the subtree. No join header is a rank-controller row. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


open Lift
variable {e : JoinDelete.Physical.Directory} {m z : Rows 6}

theorem Family.change (old : Family hs ranks ∅ d H l node X)
    (same : ∀p∈l.lines,e.base p=d.base p) :
    Family hs ranks ∅ e H l node X := by
  induction old with
  | tip live mem hold =>
    exact .tip (at_root ((live.rootAt rfl).move (e:=e) (K:=_) (fun _ _ => id) same)) mem hold
  | branch points size balanced fork _ _ apart live index ih₁ ih₂ =>
    rw [points] at same
    exact .branch points size balanced (fork.change (e:=e)
      (fun _ hp => same _ (upperVertices_subset _ (mem_upperChain.mp hp))))
      (ih₁ (fun _ h => same _ (Finset.mem_union_left _ h)))
      (ih₂ (fun _ h => same _ (Finset.mem_union_right _ h))) apart
      (at_root ((live.rootAt rfl).move (e:=e) (K:=_) (fun _ _ => id) same)) index

theorem Rooted.change (old : Rooted hs ranks d H w l)
    (same : ∀p∈l.lines,e.base p=d.base p) : Rooted hs ranks e H w l := by
  obtain ⟨live,i,X,ptr,tree⟩ := old
  exact ⟨live,i,X,ptr,tree.change same⟩

theorem partial_rank (old : Over m J) (more : Extends H J) (keep : m.keys⊆H.keys) : Over m H := by
  intro i hi
  obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (keep hi)
  rw [←old _ hi,project_lookup,project_lookup,rd,more _ _ rd]

theorem Family.detached (tree : Family hs ranks pool d H l node X) : node∉ranks := by
  cases tree with
  | tip _ mem _ => exact mem.away
  | branch _ _ _ fork left _ _ _ _ =>
    exact fun h => fork.fresh_ _ (fork.header List.mem_cons_self) (left.controller h)


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
