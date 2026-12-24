module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowLocate
import Mathlib.Tactic

/-! State the two physical links and the owner fields used by each estimated repair window. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
open PointerMachine HeapFrame Parametric Outer Catalog Kinetic Epoch.Group Group.Native IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
open IntervalTree.BucketMemory.Native.Historical (Preserves)
open scoped Classical
namespace Marker
variable {g : Point → ℕ} {ps xs ys : List Point} {p q : Point} {c : Config}
  {w frame book next after : Rows 6} {s t : Desk} {piece : Piece} {pieces_ : List Piece}
  {head_ tag : Word} {fb : Fallback} {x : Fin 6 → Word}

open Merger.Physical.SourceSplice (nextAt)
variable {m : Rows 6} {loc : Point → ℕ} {u : Desk} {tag_ : Word} {i : ℕ}

def cells (loc : Point → ℕ) (ps : List Point) := ps.map loc
def startAt (loc : Point → ℕ) (ps : List Point) := nextAt (cells loc ps) .nil
def finishAt (loc : Point → ℕ) (ps : List Point) := nextAt (cells loc ps).reverse .nil

def backward (m : Rows 6) : List ℕ → Word → Prop
  | [],_ => True
  | i::is,w => Back m i (nextAt is w) ∧ backward m is w
def forward (m : Rows 6) : List ℕ → Word → Prop
  | [],_ => True
  | i::is,w => Linked m (.ptr i) 1 (nextAt is w) ∧ forward m is w

theorem split_back (a b : List ℕ) (w : Word) :
    backward m (a++b) w ↔ backward m a (nextAt b w) ∧ backward m b w := by
  induction a with
  | nil => simp [backward]
  | cons i a ih => simp [backward,Merger.Physical.SourceSplice.nextAt_append,ih,and_assoc]

theorem split_front (a b : List ℕ) (w : Word) :
    forward m (a++b) w ↔ forward m a (nextAt b w) ∧ forward m b w := by
  induction a with
  | nil => simp [forward]
  | cons i a ih => simp [forward,Merger.Physical.SourceSplice.nextAt_append,ih,and_assoc]

theorem trail_of {is : List ℕ} (path : backward m is head_)
    (tags : ∀i∈is,Tag m i tag_) : Trail m tag_ is head_ := by
  induction is with
  | nil => trivial
  | cons i is ih => exact ⟨tags _ (.head _),path.1,ih path.2 (fun j h => tags _ (.tail _ h))⟩

def edge (loc g : Point → ℕ) (b : Piece) : Edge := ⟨.ptr (loc b.last),.ptr (g b.last)⟩
def edgeAt (loc g : Point → ℕ) (bs : List Piece) : Edge := (bs.getLast?.map (edge loc g)).getD empty

structure Tape (m : Rows 6) (loc g : Point → ℕ) (bs : List Piece) : Prop where
  back : backward m (cells loc (bs.flatMap Piece.points)).reverse .nil
  next : forward m (cells loc (bs.flatMap Piece.points)) .nil
  unique : (bs.map (fun a => g a.last)).Nodup
  pins : ∀b∈bs,Linked m (.ptr (g b.last)) 1 (.ptr (loc b.last))
  tags : ∀b∈bs,∀p∈b.points,Tag m (loc p) (.ptr (g b.last))
  written : ∀b∈bs,∀p∈b.points,Linked m (.ptr (g p)) 3 (.ptr (g b.last))

theorem last_cell (loc : Point → ℕ) (a : Piece) :
    ∃is,(cells loc a.points).reverse=loc a.last::is := by
  apply List.head?_eq_some_iff.mp
  rw [List.head?_reverse,cells,List.getLast?_map,show a.points.getLast?=some a.last from a.endpoint]
  rfl

theorem finish_append (loc : Point → ℕ) (xs : List Point) (b : Piece) :
    finishAt loc (xs++b.points)=.ptr (loc b.last) := by
  obtain ⟨is,eq⟩ := last_cell loc b
  rw [finishAt,cells,List.map_append,List.reverse_append,←cells,←cells,eq];rfl

theorem active_edge (loc g : Point → ℕ) (bs : List Piece) (b : Piece) :
    edgeAt loc g (bs++[b])=edge loc g b := by simp [edgeAt]

theorem finish_chain (loc g : Point → ℕ) (bs : List Piece) :
    finishAt loc (bs.flatMap Piece.points)=(edgeAt loc g bs).cell := by
  induction bs using List.reverseRecOn with
  | nil => rfl
  | append_singleton bs b _ =>
    rw [active_edge,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,finish_append]
    rfl

theorem front_cell (loc : Point → ℕ) (a : Piece) (w : Word) :
    tailWord (cells loc a.points).reverse w=.ptr (loc a.first) := by
  rw [tailWord,List.getLast?_reverse];rfl

end Marker
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
