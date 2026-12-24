module

public import DCH.Hull.ChartSlotArchiveFlags
import Mathlib.Tactic

/-! Writing owner field two leaves the slot, occurrence, reverse descriptor and all unrelated cells unchanged. -/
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

def Stamp (g : Point → ℕ) (p : Point) (tag : Word) (book next : Rows 6) :=
  ∃row,book.lookup (g p)=some row ∧ next=book.insert (g p) (Function.update row 2 tag)

namespace Stamp

variable {tag : Word} (edit : Stamp g p tag book book')
include edit

theorem rewrite : Blocks.Rewrite book book' [g p] := by
  obtain ⟨row,rd,rfl⟩ := edit
  exact Blocks.Rewrite.patch rd rfl

theorem get : ∃v,book'.lookup (g p)=some v ∧ v 2=tag := by
  obtain ⟨row,rd,rfl⟩ := edit
  exact ⟨_,Finmap.lookup_insert ..,rfl⟩

theorem keep {i : ℕ} {u : Slot.Row} (read : book.lookup i=some u) :
    ∃row,book'.lookup i=some row ∧ ∀f : Fin 6,f≠2 → row f=u f := by
  obtain ⟨row,rd,rfl⟩ := edit
  by_cases eq : i=g p
  · subst i
    cases Option.some.inj (rd.symm.trans read)
    exact ⟨_,Finmap.lookup_insert ..,fun _ ne => Function.update_of_ne ne ..⟩
  exact ⟨u,(Finmap.lookup_insert_of_ne _ eq).trans read,fun _ _ => rfl⟩

theorem mem {i : ℕ} : i∈book' ↔ i∈book := by
  change i∈book'.keys ↔ i∈book.keys
  rw [edit.rewrite.keys]

theorem outside {i : ℕ} (off : i≠g p) : book'.lookup i=book.lookup i :=
  edit.rewrite.outside _ (by simp [off])

theorem pins (old : Owner.Pins v db g book m H d) : Owner.Pins v db g book' m H d := by
  intro i hi root x hx
  obtain ⟨row,rd,slot,cell⟩ := old _ hi root _ hx
  obtain ⟨u,valid,same⟩ := edit.keep rd
  exact ⟨u,valid,(same 0 (by decide)).trans slot,(same 1 (by decide)).trans cell⟩

theorem cells {old now : Rows 6} (prior : Lines.Cells c T old book g)
    (read : Preserves book' now)
    (same : ∀i∈storage c.registry,now.lookup i=old.lookup i) :
    Lines.Cells c T now book' g := by
  refine ⟨read,fun _ hit => prior.apart _ (edit.mem.mp hit),?_⟩
  intro q hq
  obtain ⟨on_,⟨row,rd,fwd⟩,z,stamp,back⟩ := prior.all_ q hq
  obtain ⟨u,valid,held⟩ := edit.keep stamp
  exact ⟨on_,⟨_,(same _ (loc_mem _ on_ none)).trans rd,fwd⟩,u,valid,(held 4 (by decide)).trans back⟩

theorem off (dis : w.Disjoint (book ∪ frame)) : w.Disjoint (book' ∪ frame) := by
  intro i hi mem
  rw [Finmap.mem_union,edit.mem,←Finmap.mem_union] at mem
  exact dis _ hi mem

end Stamp

theorem MarkedPoint.cleared (old : MarkedPoint d H w mate book g L q)
    (edit : Stamp g p .nil book book') (ne : q≠p → g q≠g p) :
    MarkedPoint d H w mate book' g (L.erase p) q := by
  obtain ⟨base,i,card,row,rd,ptr,attached,off,owner,link,eq⟩ := old
  by_cases hit : q=p
  · subst q
    obtain ⟨u,at_,zero⟩ := edit.get
    obtain ⟨r,read_,saved⟩ := edit.keep owner
    cases Option.some.inj (at_.symm.trans read_)
    exact ⟨base,i,card,u,rd,ptr,attached,off,at_,link.trans (saved 4 (by decide)).symm,
      by simp [zero]⟩
  exact ⟨base,i,card,row,rd,ptr,attached,off,(edit.outside (ne hit)).trans owner,link,by simp [eq,hit]⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
