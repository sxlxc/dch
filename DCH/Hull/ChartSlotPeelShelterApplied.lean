module

public import DCH.Hull.ChartSlotPeelShelterSpine
public import DCH.Hull.ChartSlotGroveIndexTracked

public import DCH.Hull.ChartSlotGrovePortalLoop
import Mathlib.Tactic

/-! Recover both private cache links in the exact child-restricted subheap used by the next operation. -/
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


open JoinDelete.ReplyPath (credit)
variable {funds held leftCash rightCash reserve before after : ℕ}

theorem inside_online (q : Wire.Mounted (slice K D J) L d S T A B i j child leaf root)
    (before : Extends D H) (owned : ∀i∈q.fork.ownedRows,i∈K.keys → i∈H.keys)
    (linked : Online q) : Online (within q before owned) := by
  let now := within q before owned
  have copy (a : ℕ) (hi : a∈q.fork.ownedRows) (f : Fin 9) :
      Wire.word (slice K H L) a f=Wire.word L a f :=
    (now.single a hi f).trans (q.single _ hi f).symm
  refine ⟨linked.1.copy ?_,linked.2.copy ?_⟩
  · exact fun _ h f _ => copy _ (q.private_ (List.mem_append_left _
      (private_addr q.lower_ready (List.mem_map_of_mem h)))) f
  exact fun _ h f _ => copy _ (q.private_ (List.mem_append_right _
    (private_addr q.upper_ready (List.mem_map_of_mem h)))) f

structure Applied (v : Layer hs ranks d p H) (w : Word) (s c : Store 16 9) (skip : List Point)
    (ambient : Rows 9) : Prop extends Went v w s c skip where
  sleeping : Dormant v s.heap w
  enclosed : Extends H ambient
  surviving : From v.prior s.heap v.nodeOf p
  scratch : Wire.word c.heap v.child 7=Wire.word H v.child 7 ∧
    Wire.word c.heap v.root 7=Wire.word H v.root 7
  run : adapt.Runs s c (adaptiveCharge v skip) c.size

variable {fresh : Block rep}
  (call : Applied v w s c skipped K)
  (all_ : K.keys ⊆ s.heap.keys)
  (paths : LocalPaths d K H c.heap v.root)

local notation "lhs" => (v.leftBlock.lines.erase p)
local notation "rhs" => (v.rightBlock.lines.erase p)
local notation "incoming" => (slice K v.prior s.heap)
local notation "outgoing" => (slice K H c.heap)

include call all_ paths in
theorem Applied.filtered (childHull : JoinVisibility.HullList d s.heap (v.chosen.lines.erase p) Z)
    (rows : Thread s.heap v.nodeOf Z) :
    ∃q : Wire.Mounted incoming outgoing d lhs rhs (Left v Z) (Right v Z)
      v.leftNode v.rightNode v.child v.leaf v.root, Indexed q ∧ Online q ∧
      At d outgoing (lhs∪rhs) v.root q.fork.upper := by
  have outside := call.enclosed
  obtain ⟨q,index,linked,origin⟩ := call.toWent.update call.surviving call.scratch childHull rows (slice_more K v.prior s.heap)
    (slice_away call.sleeping outside)
  have contents (i) (hi : i∈q.fork.ownedRows) (live : i∈K.keys) : i∈H.keys :=
    v.pair.owned_live _ (origin i hi (all_ live))
  let now := within q v.pair.extends_ contents
  refine ⟨now,inside_index q v.pair.extends_ contents index,
    inside_online q v.pair.extends_ contents linked,now.parent.level,
    now.currentImage.upperHull,Option.map_eq_some_iff.mpr ⟨_,now.parent.data,rfl⟩,?_⟩
  intro y hy
  rw [now.fork.upperHull.handles _ hy]
  exact paths _ q.parent.level _ (slice_future K H c.heap) y hy


def LivePair (d : JoinDelete.Physical.Directory) (H : Rows 9)
    (S : Finset Point) (node : ℕ) (X : List Vertex) :=
  ∃D A B P Q i j child leaf,
    ∃q : Wire.Mounted D H d A B P Q i j child leaf node,
      Indexed q ∧ Online q ∧ A∪B=S ∧ X=q.fork.upper

theorem close_installed {l r : Block rep}
    (q : Wire.Mounted J K d S T A B i j child leaf root)
    (index : Indexed q) (linked : Online q) (live : At d K (S∪T) root q.fork.upper) (apart : Disjoint S T)
    (left : InstalledTree hs ranks d J l i A leftCash)
    (right : InstalledTree hs ranks d J r j B rightCash)
    (one : l.lines=S) (two : r.lines=T)
    (points : out.lines=S∪T) (size : out.weight=l.weight+r.weight) (balanced : l.weight=r.weight)
    (paid : leftCash+rightCash+7000*credit (S∪T)≤funds) :
    InstalledTree hs ranks d K out root q.fork.upper funds := by
  subst S T
  exact .branch (reserve:=0) points size balanced q left right apart live index (fun _ => .inr linked) (by simpa)

include call all_ paths in
theorem Applied.reassemble
    (child : InstalledTree hs ranks d incoming fresh v.nodeOf Z leftCash)
    (childSet : fresh.lines=v.chosen.lines.erase p)
    (weight : fresh.weight=v.chosen.weight)
    (sibling : OtherInstalled v incoming rightCash)
    (lines : out.lines=v.lines.erase p)
    (amount : out.weight=v.leftBlock.weight+v.rightBlock.weight) :
    ∃A,InstalledTree hs ranks d outgoing out v.root A
      (leftCash+rightCash+7000*credit (v.lines.erase p)) ∧ LivePair d outgoing out.lines v.root A := by
  have at_ := child.family.current.extend (slice_more K v.prior s.heap)
  have hull := at_.hull
  rw [childSet] at hull
  obtain ⟨q,index,linked,live⟩ := call.filtered all_ paths hull at_.thread
  rw [Layer.lines,Finset.erase_union_distrib] at lines
  have split := sides v
  have outside := v.outside
  refine ⟨q.fork.upper,?_,_,_,_,_,_,_,_,_,_,q,index,linked,lines.symm,rfl⟩
  cases h : v.side
  · have one : InstalledTree hs ranks d incoming fresh v.leftNode (Left v Z) leftCash := by
      simpa [Layer.nodeOf,Left,h] using child
    have two : InstalledTree hs ranks d incoming v.rightBlock v.rightNode (Right v Z) rightCash := by
      simpa [OtherInstalled,Layer.other,Right,pair,h] using sibling
    refine close_installed q index linked live split one two ?_ ?_ lines ?_ ?_ ?_
    · simpa [Layer.chosen,h] using childSet
    · exact (Finset.erase_eq_of_notMem (by simpa [Layer.other,h] using outside)).symm
    · rw [weight];simpa [Layer.chosen,h] using amount
    · rw [weight];simpa [Layer.chosen,h] using v.balanced
    · rw [Layer.lines,Finset.erase_union_distrib]
  · have one : InstalledTree hs ranks d incoming v.leftBlock v.leftNode (Left v Z) rightCash := by
      simpa [OtherInstalled,Layer.other,Left,pair,h] using sibling
    have two : InstalledTree hs ranks d incoming fresh v.rightNode (Right v Z) leftCash := by
      simpa [Layer.nodeOf,Right,h] using child
    refine close_installed q index linked live split one two ?_ ?_ lines ?_ ?_ ?_
    · exact (Finset.erase_eq_of_notMem (by simpa [Layer.other,h] using outside)).symm
    · simpa [Layer.chosen,h] using childSet
    · rw [weight];simpa [Layer.chosen,h] using amount
    · rw [weight];simpa [Layer.chosen,h] using v.balanced
    · rw [Layer.lines,Finset.erase_union_distrib];omega


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
