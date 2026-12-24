module

public import DCH.Hull.ChartSlotGroveIndexSoloPair
public import DCH.Hull.ChartSlotGrovePeerLeaf
import Mathlib.Tactic

/-! Close the unique bottom pair of any measured deletion and install the reconstructed caller family. -/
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
open JoinDelete.Physical.ForkPath.Borrowed
open SingletonEdit.Upper (side)
open Wire (Scanned)

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {ranks : Finset ℕ} {v : Layer hs ranks d p H}
  {I : Merger.Inputs} {loc name : Point → ℕ} {dir ll rr : ℕ}
  {P Q U V E F Z W : List Vertex} {skipped : List Point}
  {b a c u : Store 16 9} {w : Word}

local notation "report_" => (packet v.lines p)
local notation "lowerRows" => v.pair.fork.lowerCache
local notation "upperRows" => v.pair.fork.upperCache

open Parametric
open Outer (Block)


variable {L D : Rows 9} {n : ℕ} {out prior : Block rep} {z : Vertex}
  {Sound : Rows 9 → Rows 9 → Finset Point → Prop}


variable {l : Block rep}
open JoinDelete.Physical.JoinFork (extends_mem)
variable {work : ℕ} {xs : List (Finset Point)}

open Descent (Machine Untouched marker Search)
open Lift (Kept)
open SingletonEdit.Join (potential)
variable {src dst end_ : Machine} {m k frame : Rows 6} {mate : ℕ → ℕ}
  {e : Destination hs ranks d p K}

theorem bottom_mount (res : Replaced hs ranks d p H node x n src dst L e S)
    (shape : Operands d (e.scene.leftBlock.lines.erase p) (e.scene.rightBlock.lines.erase p)
      (Left e.scene []) (Right e.scene [])) :
    let v := e.scene
    let lhs := v.leftBlock.lines.erase p
    let rhs := v.rightBlock.lines.erase p
    ∃q : Wire.Mounted (slice L v.prior L) (slice H e.heap L) d lhs rhs
      (Left v []) (Right v []) v.leftNode v.rightNode v.child v.leaf v.root,
      Indexed q ∧ At d (slice H e.heap L) (lhs∪rhs) v.root q.fork.upper := by
  let v := e.scene
  let fork := expand v.pair e.more
  have safe := fork.protected_ v.lhs.current.vertical v.rhs.current.vertical
    v.top (fork.solo (v.solo e.terminal) v.top v.px).1
  obtain ⟨_,done_⟩ := res.run
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,snd,_⟩ := done_.result.path.records
  obtain ⟨q,index,old⟩ := snd.mounted v.other_side v.children (v.single e.terminal) v.px
    v.index shape v.apart safe
  have kept (i) (hi : i∈q.fork.ownedRows) (before : i∈H.keys) : i∈e.heap.keys :=
    v.pair.owned_live _ (old i hi (res.links.keys.symm ▸ before))
  let now := mount_in q v.pair.extends_ kept
  refine ⟨now,index,now.parent.level,now.currentImage.upperHull,
    Option.map_eq_some_iff.mpr ⟨_,now.parent.data,rfl⟩,?_⟩
  intro y hy
  rw [now.fork.upperHull.handles _ hy]
  exact res.localPaths _ q.parent.level _ (slice_future H e.heap L) y hy

theorem terminalClosure (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (p : Point) :
    TerminalClosure hs ranks d p := by
  intro H K L node x n s t e S last res pts size
  let v := e.scene
  let fresh := ((BlockState.primary hs).erase v.chosen p).ret
  have childSet : fresh.lines=v.chosen.lines.erase p :=
    (BlockState.primary hs).erase_set _ _ v.selected_point
  have weight : fresh.weight=v.chosen.weight := (BlockState.eraseCall hs _ p).property.weight
  have hit : p∈last.lines := pts.symm ▸ upperVertices_subset _ (mem_upperChain.mp v.hit)
  have lines : ((BlockState.primary hs).erase last p).ret.lines=v.lines.erase p :=
    ((BlockState.primary hs).erase_set _ _ hit).trans (congrArg (fun S => Finset.erase S p) pts)
  have amount : ((BlockState.primary hs).erase last p).ret.weight=v.leftBlock.weight+v.rightBlock.weight :=
    (BlockState.eraseCall hs last p).property.weight.trans size
  obtain ⟨Z,child⟩ := terminal_leaf res
  have low : JoinVisibility.HullList d (slice L v.prior L) (v.chosen.lines.erase p) Z := by
    rw [←childSet];exact child.current.hull
  have nil_ : Z=[] := by
    have single : v.chosen.lines={p} :=
      v.selected_tree.line_leaf v.selected e.terminal v.selected_point
    have h := low.points
    rw [single,Finset.erase_singleton,SingletonEdit.Upper.empty] at h
    simpa using h
  subst Z
  obtain ⟨q,index,live⟩ := bottom_mount res (child_layout low)
  exact family_rejoin (v:=v) q index live child childSet weight (terminal_sibling res) lines amount

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
