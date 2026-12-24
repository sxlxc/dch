module

public import DCH.Hull.ChartSlotPeelAnchorStack
public import DCH.Hull.ChartSlotGrovePeerSibling
public import DCH.Hull.ChartSlotGroveIndexWeighed
public import DCH.Hull.ChartSlotGrovePortalEntry
import Mathlib.Tactic

/-! Install the ledger for this very call in the caller's restricted and reassembled family. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index.Priced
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


open JoinDelete.ReplyPath (credit)
variable {funds held leftCash rightCash reserve before after : ℕ}

open Charged (Ledger)
open Compact.Zig.RimDelete (count_delta visible_count)
open JoinDelete (inputsAt)
open Merger.Physical.PaperReplace.Direct.Junction.Gaps
local notation "size_" => Compact.Zig.RimDelete.count
local notation "lowerRate" => (Compact.Zig.Port.Anchor.rate Books.rate)
local notation "lowerSpace" => (Compact.Zig.Port.Anchor.capacity Books.rate)
local notation "input_" => (packet v.chosen.lines p)
variable {e e' : Ledger} {ticks high : ℕ}
variable {rate : ℕ} {st : Option Ledger}

variable {r : Block rep}
variable {db da lb rb : Archive}

variable {socket : Archive → Archive}
structure Commit (v : Layer hs ranks d p H) (w : Word) (s c : Store 16 9) (skip : List Point)
    (ambient : Rows 9) (st : Option Ledger) (e : Ledger) (ticks high : ℕ) : Prop extends Went v w s c skip where
  sleeping : Dormant v s.heap w
  enclosed : Extends H ambient
  surviving : From v.prior s.heap v.nodeOf p
  scratch : Wire.word c.heap v.child 7=Wire.word H v.child 7 ∧
    Wire.word c.heap v.root 7=Wire.word H v.root 7
  run : Visit v st s e c ticks high
  again : Renewed v e c.heap

variable {fresh : Block rep}
  (call : Commit v w s c skipped K st e ticks high)
  (all_ : K.keys ⊆ s.heap.keys)
  (paths : LocalPaths d K H c.heap v.root)

local notation "lhs" => (v.leftBlock.lines.erase p)
local notation "rhs" => (v.rightBlock.lines.erase p)
local notation "incoming" => (slice K v.prior s.heap)
local notation "outgoing" => (slice K H c.heap)

include call all_ paths in
theorem Commit.filtered (childHull : JoinVisibility.HullList d s.heap (v.chosen.lines.erase p) Z)
    (rows : Thread s.heap v.nodeOf Z) :
    ∃q : Wire.Mounted incoming outgoing d lhs rhs (Left v Z) (Right v Z)
      v.leftNode v.rightNode v.child v.leaf v.root, Indexed q ∧ Attached q (some e) ∧
      At d outgoing (lhs∪rhs) v.root q.fork.upper := by
  have outside := call.enclosed
  obtain ⟨q,index,linked,origin⟩ := call.toWent.update call.surviving call.scratch childHull rows (slice_more K v.prior s.heap)
    (slice_away call.sleeping outside)
  have contents (i) (hi : i∈q.fork.ownedRows) (live : i∈K.keys) : i∈H.keys :=
    v.pair.owned_live _ (origin i hi (all_ live))
  let now := within q v.pair.extends_ contents
  refine ⟨now,inside_index q v.pair.extends_ contents index,
    ⟨inside_online q v.pair.extends_ contents linked,call.again q⟩,now.parent.level,
    now.currentImage.upperHull,Option.map_eq_some_iff.mpr ⟨_,now.parent.data,rfl⟩,?_⟩
  intro y hy
  rw [now.fork.upperHull.handles _ hy]
  exact paths _ q.parent.level _ (slice_future K H c.heap) y hy


theorem close_pair {l r : Block rep}
    (q : Wire.Mounted J K d S T A B i j child leaf root)
    (index : Indexed q) (linked : Attached q (some e)) (live : At d K (S∪T) root q.fork.upper) (apart : Disjoint S T)
    (left : Tree rate hs ranks d J l i A lb leftCash)
    (right : Tree rate hs ranks d J r j B rb rightCash)
    (one : l.lines=S) (two : r.lines=T)
    (points : out.lines=S∪T) (size : out.weight=l.weight+r.weight) (balanced : l.weight=r.weight)
    (paid : leftCash+rightCash+rate*credit (S∪T)+e.phi≤funds) :
    Tree rate hs ranks d K out root q.fork.upper (.fork (some e) lb rb) funds := by
  subst S T
  exact .branch (reserve:=e.phi) points size balanced q left right apart live index (fun _ => ⟨linked,le_rfl⟩) paid

include call all_ paths in
theorem Commit.reassemble
    (child : Tree rate hs ranks d incoming fresh v.nodeOf Z lb leftCash)
    (childSet : fresh.lines=v.chosen.lines.erase p)
    (weight : fresh.weight=v.chosen.weight)
    (sibling : Sibling rate v incoming rb rightCash)
    (lines : out.lines=v.lines.erase p)
    (amount : out.weight=v.leftBlock.weight+v.rightBlock.weight) :
    ∃A,Tree rate hs ranks d outgoing out v.root A (plug v.side (some e) rb lb)
      (leftCash+rightCash+rate*credit (v.lines.erase p)+e.phi) := by
  have at_ := child.family.current.extend (slice_more K v.prior s.heap)
  have hull := at_.hull
  rw [childSet] at hull
  obtain ⟨q,index,linked,live⟩ := call.filtered all_ paths hull at_.thread
  rw [Layer.lines,Finset.erase_union_distrib] at lines
  have split := sides v
  have outside := v.outside
  refine ⟨q.fork.upper,?_⟩
  cases h : v.side
  · have one : Tree rate hs ranks d incoming fresh v.leftNode (Left v Z) lb leftCash := by
      simpa [Layer.nodeOf,Left,h] using child
    have two : Tree rate hs ranks d incoming v.rightBlock v.rightNode (Right v Z) rb rightCash := by
      simpa [Sibling,Layer.other,Right,pair,h] using sibling
    refine close_pair q index linked live split one two ?_ ?_ lines ?_ ?_ ?_
    · simpa [Layer.chosen,h] using childSet
    · exact (Finset.erase_eq_of_notMem (by simpa [Layer.other,h] using outside)).symm
    · rw [weight];simpa [Layer.chosen,h] using amount
    · rw [weight];simpa [Layer.chosen,h] using v.balanced
    · rw [Layer.lines,Finset.erase_union_distrib]
  · have one : Tree rate hs ranks d incoming v.leftBlock v.leftNode (Left v Z) rb rightCash := by
      simpa [Sibling,Layer.other,Left,pair,h] using sibling
    have two : Tree rate hs ranks d incoming fresh v.rightNode (Right v Z) lb leftCash := by
      simpa [Layer.nodeOf,Right,h] using child
    refine close_pair q index linked live split one two ?_ ?_ lines ?_ ?_ ?_
    · exact (Finset.erase_eq_of_notMem (by simpa [Layer.other,h] using outside)).symm
    · simpa [Layer.chosen,h] using childSet
    · rw [weight];simpa [Layer.chosen,h] using amount
    · rw [weight];simpa [Layer.chosen,h] using v.balanced
    · rw [Layer.lines,Finset.erase_union_distrib];omega


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index.Priced
