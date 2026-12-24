module

public import DCH.Hull.ChartSlotOwnerPinSoloMountPrivate
import Mathlib.Tactic

/-! Recover either child from the actual MakeSet receipt, the prior closed heap and the sibling root. -/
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

namespace Owner
open IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
variable {c : Config} {p : Point} {v : Tagged hs hp j} {s : Desk}
  {g : Point → ℕ} {book next after : Rows 6} {slot : Word} {ps : List Point}

open IntervalTree.BucketMemory.Native.Historical (Preserves)
open JoinDelete (inputsAt)
open SingletonEdit

namespace Solo

variable {fb : Fallback} {archive : Rows 6} {t : Desk} {big : 256≤j} {live : p∈v.data.live}
  {J K : Rows 9} {l r child leaf_ root : ℕ} {side : Bool}
  {S T : Finset Point} {A B : List Merger.Physical.Cell} {fork : Wire.Mounted J H d S T A B l r child leaf_ root}


open Merger.Physical.SourceSplice (Thread)
open Wire (workspace workspace_frame workspace_shield)
open Merger.Physical (Cell)
open JoinDelete.Physical (JoinFork.extends_mem)
variable {T₀ U : Rows 9} {k : Rows 6} {node : ℕ}

open JoinDelete.Physical (Singleton.Ready)
variable {o : ℕ} {ref_ : Word}

private theorem born_zero (ready : JoinDelete.Physical.Singleton.Ready J l (d.base p) o p) :
    Vertical J (d.base p) l o 0 := by
  obtain ⟨n,path⟩ := singleton_vertical ready _ List.mem_cons_self
  change Vertical J (d.base p) l o n at path
  have stop : FingerTree.Code.read J o 5=some .nil :=
    Option.map_eq_some_iff.mpr ⟨_,ready.occurrence,rfl⟩
  cases path with
  | leaf cell top end_ => exact .leaf cell top end_
  | push _ _ edge _ _ => rw [stop] at edge;cases edge

/-- Obtain the singleton operand and the entire caller frame from the actual
MakeSet rows. No fresh header, occurrence, or locator is supplied separately. -/
theorem Origin.made (before : Extends T₀ J) (closed : Closed T₀)
    (fresh : d.base p∉T₀) (ready : JoinDelete.Physical.Singleton.Ready J l (d.base p) o p)
    (block : Root d T₀ T ref_) (other : T.Nonempty) (outside : p∉T) :
    Origin J d {p} T [⟨o,d.base p,p⟩] block.cells l block.node p false := by
  let move := block.move (e:=d) before (fun _ _ => rfl)
  have ne : block.cells≠[] := by
    intro bad
    have points := block.hull.points
    rw [bad,List.map_nil] at points
    exact nonempty_chain other points.symm
  have h := born_zero ready
  have gone := earlier before closed h.origin.1.payload fresh
  have away := earlier before closed (Descent.Vertical.bottom h).first gone
  have different : l≠block.node := fun eq => away (eq.symm ▸
    Merger.Physical.SharedHandle.Retained.read_live block.count)
  have hull : JoinDelete.Physical.JoinVisibility.HullList d J {p} [⟨o,d.base p,p⟩] := by
    refine ⟨ready.thread.cells,?_,?_⟩
    · rw [BlockState.singleton_chain];rfl
    · intro y hy;obtain rfl := List.mem_singleton.mp hy;rfl
  refine ⟨⟨hull,move.hull,ready.thread,move.thread⟩,singleton_vertical ready,move.vertical,
    ⟨by simp,ne⟩,⟨different,?_⟩,rfl,outside⟩
  intro b x hx pt
  cases b
  · change x∈[⟨o,d.base p,p⟩] at hx
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨rfl,h⟩
  · have member : x.point∈block.cells.map Merger.Physical.Cell.point := List.mem_map_of_mem hx
    rw [block.hull.points,pt] at member
    exact (outside (upperVertices_subset _ (mem_upperChain.mp member))).elim

theorem Origin.grown (before : Extends T₀ J) (closed : Closed T₀)
    {base : ℕ} (fresh : base∉T₀) (ready : JoinDelete.Physical.Singleton.Ready J l base o p)
    (block : Root d T₀ T ref_) (other : T.Nonempty) (outside : p∉T) :
    Origin J (withLeaf d p l base o) {p} T [⟨o,base,p⟩] block.cells l block.node p false := by
  let d' := withLeaf d p l base o
  let peer := block.move (e:=d') (K:=T₀) (fun _ _ => id)
    (fun x hx => Function.update_of_ne (show x≠p from fun eq => outside (eq ▸ hx)) _ _)
  have base_ : d'.base p=base := Function.update_self ..
  have out := Origin.made (d:=d') before closed (by rw [base_];exact fresh)
    (o:=o) (l:=l) (by rw [base_];exact ready) peer other outside
  rw [base_] at out
  exact out


end Solo

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
