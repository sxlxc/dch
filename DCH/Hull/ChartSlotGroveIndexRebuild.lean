module

public import DCH.Hull.ChartSlotGroveIndexOrigins
public import DCH.Hull.ChartSlotGroveIndexHeads
public import DCH.Hull.ChartSlotGroveIndexCurrent
public import DCH.Hull.ChartSlotGroveIndexRefill
import Mathlib.Tactic

/-! Reassemble the two fully indexed merger tables on the updated heap, within their exact private footprint. -/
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

open JoinDelete (inputsAt)
open Merger.Physical (Cell)

local notation "left_" => (v.leftBlock.lines.erase p)
local notation "right_" => (v.rightBlock.lines.erase p)

variable {lo up : Point → ℕ} {pre post lhs rhs : List Vertex}
  (res : Resolved v w s u skipped) (put : Patched v w s u t X Y lo up pre post lhs rhs K)
  (scan : Scanned t.heap c.heap (X++Y))

include res put scan

theorem after_frame {D : Rows 9} (prior : Extends D s.heap)
    (away : ∀i∈v.pair.issued.ownedRows,i∉D.keys) : Extends D c.heap := by
  intro i row rd
  have data := prior _ _ rd
  have live := Finmap.mem_of_lookup_eq_some data
  have off : i∉v.pair.issued.ownedRows :=
    fun hit => away _ hit (Finmap.mem_of_lookup_eq_some rd)
  have prior_ : shield v s i := ⟨live,fun h => off (v.pair.private_ h)⟩
  have free := put.input.returned.fresh _ prior_
  rw [scan.2.1 _ (by rw [List.map_append];exact free),put.frame res live off]
  exact data

set_option maxHeartbeats 1000000 in
theorem remounted {D : Rows 9} (prior : Extends D s.heap)
    (away : ∀i∈v.pair.issued.ownedRows,i∉D.keys)
    (low : Lower v s a skipped loc) (heap : b.heap=a.heap)
    (high : Upper v b u name) (carry : Carry v w (a.reg 0) u)
    (shape : Operands d left_ right_ (Left v Z) (Right v Z))
    (active : ∀x∈pair v.leftCells v.rightCells v.side,x.point≠p → x∈Z)
    (links : ReturnLinks.Paired c.heap X Y v.child v.root)
    (below : Below c.heap (Left v Z) (Right v Z) X)
    (saved : Caches v s.heap c.heap X Y (Left v Z) (Right v Z) P Q U V loc name)
    (scratch : Wire.word c.heap v.child 7=Wire.word H v.child 7 ∧
      Wire.word c.heap v.root 7=Wire.word H v.root 7) :
    ∃q : Wire.Mounted D c.heap d left_ right_ (Left v Z) (Right v Z)
      v.leftNode v.rightNode v.child v.leaf v.root, Indexed q ∧
      q.fork.lower=pre++X++post ∧ q.fork.upper=lhs++Y++rhs ∧
      ∀i∈q.fork.ownedRows,i∈s.heap.keys → i∈v.pair.issued.ownedRows := by
  have eq : left_∪right_=v.lines.erase p := Finset.erase_union_distrib .. |>.symm
  obtain ⟨bot,top⟩ := kept_roots res put scan scratch
  have leaf := kept_leaf res put scan
  obtain ⟨tagsL,tagsR,emptyL,emptyR⟩ := saved.tags res low heap high put scan
  obtain ⟨first,second⟩ := slot_handles res put scan low heap high carry
  obtain ⟨left,right⟩ := levels put res scan links
  have cut := descend_first put res scan active below
  have drop : Below c.heap (pre++X++post) [] (lhs++Y++rhs) := by
    intro x hx
    obtain ⟨y,hy,pt,edge⟩ := descend_second put res scan links hx
    exact ⟨false,y,hy,pt,edge⟩
  have botHull : JoinVisibility.HullList d c.heap (left_∪right_) (pre++X++post) :=
    ⟨bot.level.cells,eq.symm ▸ put.hulls.1.points,put.hulls.1.handles⟩
  have topHull : JoinVisibility.HullList d c.heap (left_∪right_) (lhs++Y++rhs) :=
    ⟨top.level.cells,eq.symm ▸ put.hulls.2.points,put.hulls.2.handles⟩
  have lookup := saved.high
  rw [←eq] at lookup
  obtain ⟨cache₁,lview⟩ := source_view saved.low
  obtain ⟨cache₂,rview⟩ := source_view lookup
  obtain ⟨lowerCopy,downL,pubL⟩ := lview.reissue saved.low shape (sides v) bot botHull left cut first
  obtain ⟨upperCopy,downR,pubR⟩ := rview.reissue lookup (Operands.top botHull)
    (Finset.disjoint_empty_right _) top (by rw [Finset.union_empty];exact topHull) right drop second
  simp only [List.append_nil] at upperCopy
  have lower_ (i) (hi : i∈cache₁.rows) : bottomRows v P Q loc i := lview.rows.mp hi
  have upper_ (i) (hi : i∈cache₂.rows) : topRows v U V name i := by
    have ok := rview.rows.mp hi
    rw [eq] at ok
    exact ok
  have member (i) (hi : i∈cache₁.rows++cache₂.rows) :
      bottomRows v P Q loc i ∨ topRows v U V name i :=
    (List.mem_append.mp hi).imp (lower_ _) (upper_ _)
  have ne : v.child≠v.root := by
    intro bad
    exact (List.nodup_cons.mp v.pair.fork.ownsNodes.1).1 (List.mem_cons.mpr (.inl bad.symm))
  let image : Wire.Image D c.heap d left_ right_ (Left v Z) (Right v Z)
      v.leftNode v.rightNode v.child v.leaf v.root :=
    ⟨_,_,_,_,bot,top,leaf,botHull,topHull,cache₁,cache₂,
      ⟨v.pair.fork.ownsNodes.1,fun i hi => away _ (v.pair.header hi)⟩,
      distinct_levels left right ne,header_clear res put,
      fun _ hi => cache_clear put saved (member _ hi),
      fun _ hi hj => saved.separate _ (lower_ _ hi) (upper_ _ hj),
      lowerCopy,upperCopy,downL,downR,pubL,pubR⟩
  have origin (i) (hi : i∈image.ownedRows) (live : i∈s.heap.keys) : i∈v.pair.issued.ownedRows := by
    rcases List.mem_append.mp hi with one|slots
    · rcases List.mem_append.mp one with hdr|row
      · exact v.pair.header hdr
      exact v.pair.private_ (saved.previous _ (member _ row) live)
    exact slot_origin put live slots
  have free (i) (hi : i∈image.ownedRows) : i∉D.keys :=
    fun h => away _ (origin _ hi (JoinFork.extends_mem prior h)) h
  refine ⟨⟨D,c.heap,image,after_frame res put scan prior away,free,fun _ _ => rfl,
      fun _ _ _ x y => ⟨x,y⟩⟩,?_,rfl,rfl,origin⟩
  refine ⟨?_,?_,?_,emptyL,emptyR⟩
  · change Anchors c.heap cache₁.a cache₁.b (Left v Z) (Right v Z)
    rw [lview.2.2.1,lview.2.2.2.1]
    exact saved.marks
  · intro i hi
    change i∈[v.pair.fork.childDir,cache₁.l,cache₁.r] at hi
    rw [lview.1,lview.2.1] at hi
    exact tagsL _ hi
  · intro i hi
    change i∈[v.pair.fork.topDir,cache₂.l,cache₂.r] at hi
    rw [rview.1,rview.2.1] at hi
    exact tagsR _ hi

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
