module

public import DCH.Hull.ChartSlotEraseEntry
import Mathlib.Tactic

/-! Visible vertices can locate their current slot by following their incidence descriptor. Only the first word of an origin cell changes during promotion. -/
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

/-- Field three of the incidence descriptor is a stable pointer to a
separate origin record. The other fields of the origin are private. -/
def Origin (c : Config) (g : Point → ℕ) (frame : Rows 6) (p : Point) : Prop :=
  ∃v,frame.lookup (c.registry.nodes.address (.line (c.tag p)))=some v ∧ v 3=.ptr (g p)

def Position (v : Tagged hs hp j) (db : Slot.Table (epochHeight j)) (g : Point → ℕ)
    (book : Rows 6) : Prop :=
  ∀r∈v.data.frame.epoch.head.ranks.flatten,∀p∈UpperChain (v.data.frame.epoch.head.blocks.get r).lines,
    ∃row,book.lookup (g p)=some row ∧ row 0=.ptr (db.addr r)

structure Redirect (g : Point → ℕ) (ps : List Point) (slot : Word) (book next : Rows 6) : Prop where
  keys : next.keys=book.keys
  rows : ∀i,next.lookup i=if i∈ps.map g then
    (book.lookup i).map (fun v => Function.update v 0 slot) else book.lookup i

theorem Redirect.keep (e : Redirect g ps slot book next) :
    Blocks.Rewrite book next (ps.map g) := by
  refine ⟨e.keys,fun i off => (e.rows i).trans (ite_eq_right off),?_⟩
  intro i v hit
  rw [e.rows,hit]
  split
  · exact ⟨_,rfl,rfl⟩
  · exact ⟨_,rfl,rfl⟩

theorem Redirect.start (g : Point → ℕ) (slot : Word) (book : Rows 6) :
    Redirect g [] slot book book := ⟨rfl,by simp⟩

theorem Redirect.prepend {r : Slot.Row} (old : book.lookup (g p)=some r)
    (changed : Redirect g ps slot (book.insert (g p) (Function.update r 0 slot)) after) :
    Redirect g (p::ps) slot book after := by
  have patch : Blocks.Rewrite book (book.insert (g p) (Function.update r 0 slot)) [g p] :=
    Blocks.Rewrite.patch old rfl
  refine ⟨changed.keys.trans patch.keys,?_⟩
  intro i;rw [changed.rows]
  by_cases same : i=g p
  · subst i; simp [old]
  · simp [same,Finmap.lookup_insert_of_ne _ same]

structure Layout (book w frame : Rows 6) (s : Desk) : Prop where
  heap : s.heap=book ∪ (w ∪ frame)
  apart : book.Disjoint (w ∪ frame)
  dis : w.Disjoint frame

theorem Layout.lookup (ok : Layout book w frame s) {i} {u : Slot.Row}
    (hit : book.lookup i=some u) : s.heap.lookup i=some u := by
  rw [ok.heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some hit),hit]

theorem Layout.saved (ok : Layout book w frame s) {i} {u : Slot.Row}
    (hit : w.lookup i=some u) : s.heap.lookup i=some u := by
  rw [ok.heap,Finmap.union_comm_of_disjoint ok.apart,
    Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_of_lookup_eq_some hit))),
    Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some hit),hit]

theorem Layout.resident (ok : Layout book w frame s) {i} {u : Slot.Row}
    (hit : frame.lookup i=some u) : s.heap.lookup i=some u := by
  rw [ok.heap,Finmap.union_comm_of_disjoint ok.apart,Finmap.union_comm_of_disjoint ok.dis,
    Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_of_lookup_eq_some hit))),
    Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some hit),hit]

theorem Layout.assemble (ok : Layout book w frame s) :
    s.heap=w ∪ (book ∪ frame) ∧ w.Disjoint (book ∪ frame) ∧ book.Disjoint frame := by
  have split := (Finmap.disjoint_union_right ..).mp ok.apart
  refine ⟨?_,(Finmap.disjoint_union_right ..).mpr ⟨split.1.symm,ok.dis⟩,split.2⟩
  rw [ok.heap,← Finmap.union_assoc,Finmap.union_comm_of_disjoint split.1,Finmap.union_assoc]

theorem Layout.opened (eq : s.heap=w ∪ (book ∪ frame)) (dis : w.Disjoint (book ∪ frame))
    (apart : book.Disjoint frame) : Layout book w frame s := by
  have split := (Finmap.disjoint_union_right ..).mp dis
  refine ⟨?_,(Finmap.disjoint_union_right ..).mpr ⟨split.1.symm,apart⟩,split.2⟩
  rw [eq,← Finmap.union_assoc,Finmap.union_comm_of_disjoint split.1,Finmap.union_assoc]

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
