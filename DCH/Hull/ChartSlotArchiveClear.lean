module

public import DCH.Hull.ChartSlotArchiveCleared
import Mathlib.Tactic

/-! Retire a card by following its ticket to the owner and clearing field two. Neither the incidence descriptor nor the slot and occurrence links change. -/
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
  {past : Grove.Archived rep j} {L : Finset Point} {K : Rows 9} {next : ℕ → ℕ}
  {d' : JoinDelete.Physical.Directory}

def clearCard : Script 39 6 :=
  ops [.read 38 4 32,.assignment (.clear 34),.write 32 2 34]

structure Touched (g : Point → ℕ) (p : Point) (tag : Word) (h k book next : Rows 6) : Prop where
  change : Stamp g p tag book next
  same : ∀i,i≠g p → k.lookup i=h.lookup i
  read : Preserves next k
  keys : k.keys=h.keys

theorem Holds.update (old : Holds c v d db ids s m w H mate r book g td xs)
    {tag : Word} (mem : p∈v.book.domain)
    (changed : Touched g p tag s.heap t.heap book book') (saved : Retained s t) :
    Holds c v d db ids t m w H mate r book' g td xs := by
  have edit := changed.change
  have here := (old.ranks.cells.all_ _ mem).live
  have preserve (i) (hit : i∈storage c.registry) : t.heap.lookup i=s.heap.lookup i :=
    changed.same _ fun eq => old.ranks.cells.apart _ here (eq ▸ hit)
  have data_ := old.ranks
  refine ⟨⟨?_,data_.tag,?_,?_,data_.off,fun i h z => data_.apart i h (edit.mem.mp z),
    edit.pins data_.old,edit.cells data_.cells changed.read preserve,
    ⟨data_.stored.registry.mono ?_,data_.stored.closed,data_.stored.bound⟩,data_.names⟩,
    ⟨?_⟩,?_⟩
  · exact data_.layout.retag (fun _ _ => rfl) (fun _ h => ⟨h,rfl⟩)
      saved.same saved.top saved.bottom
  · rw [saved.number];exact data_.count
  · intro i row rd
    have off : i≠g p := fun eq => data_.apart _ (Finmap.mem_of_lookup_eq_some rd) (eq.symm ▸ here)
    exact (changed.same _ off).trans (data_.read _ _ rd)
  · intro i u hu
    exact preserve _ (loc_mem _ hu i)
  · intro i hit
    rw [edit.mem] at hit
    rw [changed.keys];exact old.separate.clean _ hit
  · intro q hq
    obtain ⟨i,hi,eq,row,rd,ptr⟩ := old.contacts q hq
    have away : i≠g p := fun e => (old.separate.clean _ (.inr (.inl here))).2.1
      (e ▸ Finset.mem_union_left _ hi)
    exact ⟨i,hi,eq,row,(changed.same i away).trans rd,ptr⟩

set_option maxRecDepth 4096 in
theorem Holds.clear_runs (old : Holds c v d db ids s m w H mate r book g td xs)
    (one : TicketTree.Unique td v.book) (mem : a∈td.ids) (coord : td.coord a=p)
    (ptr : s.reg 38=.ptr a) (live : p∈v.data.live) :
    ∃t book',(clearCard.code 0).Runs s t 6 s.size ∧ Retained s t ∧ t.reg 38=s.reg 38 ∧
      Holds c v d db ids t m w H mate r book' g td xs ∧
      Touched g p .nil s.heap t.heap book book' := by
  have known := live_tickets v p live
  obtain ⟨i,hi,key,u,rd,ref⟩ := old.contacts p known
  have eq := one.unique i hi a mem (key.trans coord.symm)
  subst i
  obtain ⟨row,owner,_⟩ := (old.ranks.cells.all_ _ known).reverse
  let next := book.insert (g p) (Function.update row 2 .nil)
  let t : Bench := ⟨((s.put 32 (.ptr (g p))).put 34 .nil).reg,
    s.heap.insert (g p) (Function.update row 2 .nil)⟩
  have full := old.ranks.cells.kept _ _ owner
  have ev : clearCard.exec s=some t := by
    simp [clearCard,ops,Script.exec,Atom.exec,Assignment.eval,t,Store.put,ptr,rd,ref,full]
  have saved : Retained s t := ⟨by funext j;fin_cases j <;> rfl,rfl,rfl,rfl⟩
  have edit : Stamp g p .nil book next := ⟨row,owner,rfl⟩
  have rewrite : Blocks.Rewrite s.heap t.heap [g p] := Blocks.Rewrite.patch full rfl
  have changed : Touched g p .nil s.heap t.heap book next := by
    refine ⟨edit,fun j ne => rewrite.outside _ (by simp [ne]),?_,rewrite.keys⟩
    intro j r read_
    by_cases same : j=g p
    · subst j
      simp only [next,Finmap.lookup_insert,Option.some.injEq] at read_
      subst r
      exact Finmap.lookup_insert ..
    rw [edit.outside same] at read_
    exact (rewrite.outside _ (by simp [same])).trans (old.ranks.cells.kept _ _ read_)
  exact ⟨t,next,(clearCard.sound 0 ev).1,saved,rfl,old.update known changed saved,changed⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
