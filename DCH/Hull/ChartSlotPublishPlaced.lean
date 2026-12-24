module

public import DCH.Hull.ChartSlotPublishBridge
import Mathlib.Tactic

/-! At entry the registry has already returned the updated ticket. Before promotion the slots still contain the old blocks and the writable table also covers the inserted point. -/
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


structure Naming (c : Config) (T : TicketBook) (j : ℕ) (r : Option FallbackRow) : Prop where
  decode : c.point=T.decode
  level : c.exponent=j
  saved : ∀fb,r=some fb → fb.point∈T.domain ∧ fb.Valid c.tag

theorem Naming.insert (old : Naming c T j r) (tag : c.tag=T.tag)
    (add : Lines.Change c b m k ln a h p) :
    let y := (T.intern p).ret
    Naming (withBook b y) y j (some (ensureRow (withBook b y) p r)) := by
  have level : b.exponent=j := by
    rcases add.result with ⟨rfl,_⟩|⟨d,rfl,_⟩ <;> exact old.level
  refine ⟨rfl,level,?_⟩
  rintro fb eq
  cases Option.some.inj eq
  cases r with
  | none => exact ⟨(T.intern_ok p).2.1,rfl,rfl⟩
  | some row =>
    obtain ⟨mem,valid⟩ := old.saved row rfl
    refine ⟨(T.intern_ok p).1.old mem,?_⟩
    change row.Valid (T.intern p).ret.tag
    rw [tag] at valid
    unfold IntervalTree.Sentinels.Symbolic.RecordKeys.Row.Valid IntervalTree.Sentinels.Symbolic.powers at valid ⊢
    rw [(T.intern_ok p).1.tag row.point mem];exact valid

structure WithLinks (c : Config) (v : Tagged hs hp j) (d : JoinDelete.Physical.Directory)
    (db : Slot.Table (epochHeight j)) (ids : List ℕ) (s : Bench) (m w : Rows 6)
    (H : Rows 9) (mate : ℕ → ℕ) (r : Option FallbackRow) (book : Rows 6) (g : Point → ℕ)
    (links : Lines.Links) : Prop where
  layout : Layout c v d db ids (desk s) m w H mate r
  tag : c.tag=v.book.tag
  count : Lines.Number (s.reg 37) v.book.next
  read : Preserves w s.heap
  off : ∀l∈w,l∉storage c.registry
  apart : w.Disjoint book
  old : Owner.Pins v db g book m H d
  cells : Lines.Cells c v.book s.heap book g
  stored : Lines.Stored c s.heap links v.book
  names : Naming c v.book j r

abbrev Placed (c : Config) (v : Tagged hs hp j) (d : JoinDelete.Physical.Directory)
    (db : Slot.Table (epochHeight j)) (ids : List ℕ) (s : Bench) (m w : Rows 6)
    (H : Rows 9) (mate : ℕ → ℕ) (r : Option FallbackRow) (book : Rows 6) (g : Point → ℕ) :=
  WithLinks c v d db ids s m w H mate r book g v.data.idx.db.links

structure Ticket (c : Config) (B : TicketBook) (s : Bench) (w book : Rows 6) (p : Point) (a : ℕ) : Prop where
  x : s.reg 0=.scalar p.1
  y : s.reg 1=.scalar p.2
  ptr : s.reg 38=.ptr a
  row : ∃v,s.heap.lookup a=some v ∧ v 3=Lines.power ((B.intern p).ret.tag p)
  free : a∉storage c.registry
  outside : a∉w
  separate : a∉book
  prior : p∈B.domain → Lines.Connection c s.heap a (B.tag p) p

structure Admitted (c : Config) (v y : Tagged hs hp j) (d : JoinDelete.Physical.Directory)
    (db : Slot.Table (epochHeight j)) (ids : List ℕ) (s : Bench) (m w : Rows 6)
    (H : Rows 9) (mate : ℕ → ℕ) (r : Option FallbackRow) (book frame : Rows 6)
    (g : Point → ℕ) (p : Point) : Prop where
  layout : Layout c v d db ids (desk s) m w H mate r
  tag : c.tag=y.book.tag
  count : s.reg 37=Lines.power y.book.next
  heap : s.heap=w ∪ (book ∪ frame)
  split : w.Disjoint (book ∪ frame)
  apart : book.Disjoint frame
  old : Owner.Pins v db g book m H d
  directory : Owner.Directory c g book frame y.data.live
  cells : Lines.Cells c y.book s.heap book g
  stored : Lines.Stored c frame v.data.idx.db.links y.book
  x : s.reg 0=.scalar p.1
  y_ : s.reg 1=.scalar p.2
  arg : s.reg 32=exponent c p
  handle : s.reg 33=incidence c p
  active : c.line (c.tag p)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
