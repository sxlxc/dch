module

public import DCH.Hull.ChartSlotPublishCarry
import Mathlib.Tactic

/-! Recover ownership and separation from a single registry state. A returning ticket is identified by coordinate uniqueness. -/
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

open Buckets (Config)
variable {c : Config}

open IntervalTree.BucketMemory.Native.Historical (Preserves)
open IntervalTree.Sentinels.Symbolic.RecordKeys (Row)
open Merger.Physical.BridgeCode (Script Atom ops assign)
variable {k z : Rows 6} {p : Point} {v : Tagged hs hp j}
  {fb : IntervalTree.Sentinels.Symbolic.RecordKeys.Row}


open Buckets
open Buckets.Lines (Bench Code39)
open IntervalTree.BucketMemory.Native (storage loc_mem)
variable {book book' : Rows 6} {g f : Point → ℕ} {T : TicketBook}
  {r : Option FallbackRow} {s t : Bench} {b : Config} {ln : Lines.Links}


variable {td te : TicketTree.Directory} {xs ys : List ℕ} {P : ℕ}
  {u : Bench} {q : Point} {charge : ℕ}

theorem Holds.ticket (old : Holds c v d db ids s m w H mate r book g td xs)
    (one : TicketTree.Unique td (v.book.intern p).ret) (mem : a∈td.ids)
    (coord : td.coord a=p) (ptr : s.reg 38=.ptr a)
    (arg : ∃row,s.heap.lookup a=some row ∧ row 3=Lines.power ((v.book.intern p).ret.tag p))
    (x : s.reg 0=.scalar p.1) (y : s.reg 1=.scalar p.2) :
    Ticket c v.book s w book p a := by
  have miss (hit : Lines.Footprint c w book a) : False :=
    (old.separate.clean _ hit).2.1 (Finset.mem_union_left _ mem)
  exact ⟨x,y,ptr,arg,fun m => miss (.inr (.inr m)),fun m => miss (.inl m),
    fun m => miss (.inr (.inl m)),old.contacts.connection old.ranks.cells one mem coord⟩

theorem Holds.initial (hs : Merger.Spec op rep φ C) (hp : VerticalHeap V D) (j : ℕ)
    (d : JoinDelete.Physical.Directory) (s : Bench) (c : Config) (g : Point → ℕ)
    (level : Header.Level (s.reg 5) j) (empty : handles (ports (desk s))=vacant (s.reg 5))
    (top : s.reg 35=.nil) (count : s.reg 37=.nil)
    (tag : c.tag=TicketBook.empty.tag) (decode : c.point=TicketBook.empty.decode) (lvl : c.exponent=j)
    (registry : c.registry=IntervalTree.Registry.Native.emptyDirectory)
    (extra : c.extra=IntervalTree.Registry.Native.emptyExtra) :
    Holds c (Tagged.init hs hp j).ret d (Slot.Table.empty _) [] s ∅ ∅ ∅ (fun _ => 0) none ∅ g td xs := by
  have no : c.registry.nodes.live=∅ := by rw [registry];rfl
  have empty_ : storage c.registry=∅ := by
    ext i
    simp [Enrol.storage_iff,no]
  have blank := IntervalTree.Registry.Native.empty_rep s.heap
  refine ⟨⟨Layout.empty hs hp j d _ c level empty top,tag,.inl ⟨rfl,count⟩,fun _ _ h => by simp at h,
    ?_,Finmap.disjoint_empty _,?_,Lines.Cells.empty ..,?_,⟨decode,lvl,by simp⟩⟩,⟨?_⟩,?_⟩
  · simp [Finmap.mem_iff]
  · intro i hi;cases hi
  · constructor
    · rw [registry,extra];exact blank.1
    · rw [registry];exact blank.2
    · intro i h;simp [Config.line,no] at h
  · simp [Finmap.mem_iff,empty_]
  · rintro q ⟨i,hi⟩
    change none=some i at hi
    contradiction

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
