module

public import DCH.Hull.ChartSlotGrovePiece
import Mathlib.Tactic

/-! The two old public threads and their recorded lengths are disjoint from every update performed by the two private calls. -/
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


open Wire (pair Mounted)
open Merger.Physical.SharedHandle.Alignment (locate)
open Merger.Physical (Cell)
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ}


namespace Prepare
open JoinDelete.Physical.ForkPath (Packet)
open Merger.Physical (head Chain)
open JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Trim (Receipt)

variable {v : Layer hs ranks d p H} {s t u : Store 16 9} {skipped : List Point} {loc : Point → ℕ}

open SingletonEdit.Upper (side)
open JoinDelete.Physical.ReplyCopy (Passed)
variable {b : Store 16 9} {name : Point → ℕ}

local notation "report_" => (packet v.lines p)
local notation "input_" => (packet v.chosen.lines p)

open SingletonEdit (Counted)
open SingletonEdit.Upper (scope)
open SingletonEdit.Patch (Installed)
open Merger.Physical.SourceSplice (build_chain Chain.hasPayload firstWord ptr headAddr)
open Merger.Physical.SharedHandle (base_copy)

variable {pre post Xs Ys : List Merger.Physical.Cell} {ls : List Point}

def publicNodes (v : Layer hs ranks d p H) :=
  scope v.child v.pair.fork.lower ++ scope v.root v.pair.fork.upper

def sleeping (v : Layer hs ranks d p H) :=
  v.pair.fork.lowerCache.rows++v.pair.fork.upperCache.rows

theorem categories (v : Layer hs ranks d p H) (hi : i∈publicNodes v) :
    i∈v.pair.issued.ownedRows ∧ i∉sleeping v := by
  have cut : i∈[v.root,v.child,v.leaf] ∨
      i∈(v.pair.fork.lower++v.pair.fork.upper).map Merger.Physical.Cell.addr := by
    simp only [publicNodes,scope,List.map_append,List.mem_append,List.mem_cons,List.not_mem_nil] at hi ⊢
    tauto
  exact cut.elim
    (fun h => ⟨v.pair.header h,header_private v h⟩)
    (fun h => ⟨List.mem_append_right _ h,fun m => v.pair.fork.cacheApart m h⟩)

theorem disjoint_public (v : Layer hs ranks d p H) :
    (scope v.child v.pair.fork.lower).Disjoint (scope v.root v.pair.fork.upper) := by
  have neq : v.root≠v.child := by
    have d := (List.nodup_cons.mp v.pair.fork.ownsNodes.1).1
    exact fun eq => d (List.mem_cons.mpr (.inl eq))
  intro i a b
  rcases List.mem_cons.mp a with e|l <;> rcases List.mem_cons.mp b with f|r
  · exact neq (f.symm.trans e)
  · exact v.pair.fork.headerApart (show i∈[v.root,v.child,v.leaf] by simp [e])
      (by rw [List.map_append];exact List.mem_append_right _ r)
  · exact v.pair.fork.headerApart (show i∈[v.root,v.child,v.leaf] by simp [f])
      (by rw [List.map_append];exact List.mem_append_left _ l)
  · exact v.pair.fork.disjointLevels l r

theorem active_rows (res : Resolved v w s u skipped) : Reads s.heap u.heap (publicNodes v) := by
  intro i hi f
  obtain ⟨in_,off⟩ := categories v hi
  rw [Wire.word,FingerTree.Code.read,res.frame (pending_live res.old in_) off];rfl

theorem base_away (v : Layer hs ranks d p H) (hx : x.point∈v.lines) (base : x.base=d.base x.point) :
    x.base∉sleeping v := by
  have live : d.base x.point∈v.prior.keys := (Finset.mem_union.mp hx).elim v.lhs.base v.rhs.base
  rw [base]
  exact fun hi => v.pair.fresh_ _ (v.pair.private_ hi) live

theorem active_level (res : Resolved v w s u skipped)
    (level : SingletonEdit.Counted s.heap i X) (sub : ∀a∈scope i X,a∈publicNodes v)
    (pts : X.map Merger.Physical.Cell.point=UpperChain v.lines)
    (bases : ∀x∈X,x.base=d.base x.point) :
    SingletonEdit.Counted u.heap i X := by
  refine copy_level level (fun _ hi => active_rows res _ (sub _ hi)) ?_
  intro x hx f _
  have hit : x.point∈UpperChain v.lines := by rw [←pts];exact List.mem_map_of_mem hx
  obtain ⟨_,lk,_⟩ := (Merger.Physical.SourceSplice.Chain.hasPayload level.chain.cells hx).2
  have off := base_away v (upperVertices_subset _ (mem_upperChain.mp hit)) (bases _ hx)
  rw [Wire.word,FingerTree.Code.read,res.frame (Finmap.mem_of_lookup_eq_some lk) off];rfl

theorem Resolved.levels (res : Resolved v w s u skipped) :
    SingletonEdit.Counted u.heap v.child v.pair.fork.lower ∧ SingletonEdit.Counted u.heap v.root v.pair.fork.upper := by
  constructor
  · exact active_level res ⟨res.old.lowerLevel.level,
      Option.map_eq_some_iff.mpr ⟨_,res.old.lowerLevel.data,rfl⟩⟩
      (fun _ hi => List.mem_append_left _ hi)
      v.pair.fork.lowerHull.points v.pair.fork.lowerHull.handles
  · exact active_level res ⟨res.old.parent.level,
      Option.map_eq_some_iff.mpr ⟨_,res.old.parent.data,rfl⟩⟩
      (fun _ hi => List.mem_append_right _ hi)
      v.pair.fork.upperHull.points v.pair.fork.upperHull.handles

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
