module

public import DCH.Hull.ChartSlotArchiveRegistered
public import DCH.Hull.ChartSlotArchiveCarry
import Mathlib.Tactic

/-! Every stale and live flag survives a rank promotion. Only the fresh point receives a new marker. -/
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


open Grove Grove.Historical
variable {s₀ : Blocks.Work} {cells : List Merger.Physical.Cell} {handle : Word}
  {held middle : Rows 6} {e : Slot.Table (epochHeight j)}

theorem ArchiveMarks.expand (state : Blocks.State v db ids s₀ m)
    (before : ArchivedForest v past d db m H)
    (marks : ArchiveMarks v past d w H mate book g) (p : Point) (big room fresh_)
    (current : carryOutput v past p big room fresh_ d d' e k K)
    (saved : CardLinks H w z) (spare : Spared H w mate K z next)
    (old : Preserves book held) (same : ∀q∈v.book.domain,f q=g q)
    (plant : Owner.Planted f cells handle held middle) (init : Owner.Installed d' z p f middle book')
    (latched : Latched (v.add p big room fresh_).ret d' z book' f)
    (out : WithLinks c (v.add p big room fresh_).ret d' e js t k z K next r book' f ln)
    (safe_ : Fresh v past p) :
    ArchiveMarks (v.add p big room fresh_).ret (Historical.after v past p big room fresh_) d' z K next book' f := by
  let b := (v.add p big room fresh_).ret
  let src := Historical.after v past p big room fresh_
  let u := selected v p big room fresh_
  have live : b.data.live=Insert.insert p v.data.live := (v.data.frame.add p big room fresh_).geometry
  have in_ : p∈b.data.live := live.symm ▸ Finset.mem_insert_self ..
  intro i hi q hq
  by_cases alive : q∈b.data.live
  · have hi' : q∈(original b i).lines := by
      rw [original,current.1.1.live _ hi]
      exact Finset.mem_inter.mpr ⟨hq,alive⟩
    exact latched.marks out _ hi _ hi'
  have ne : q≠p := fun eq => alive (eq.symm ▸ in_)
  have selection := (Slot.tagged_choice v p big room fresh_).choose_spec
  obtain ⟨a,ha,h⟩ : ∃a∈v.data.frame.epoch.head.ranks.flatten,q∈(past a).lines := by
    change q∈(Function.update past u (promoted v past p) i).lines at hq
    by_cases eq : i=u
    · subst i;rw [Function.update_self] at hq
      obtain ⟨x,hx,member⟩ := ((promoted_data state big before.1 safe_).1 q |>.mp hq).resolve_left ne
      exact ⟨x,retired_active hx,member⟩
    rw [Function.update_of_ne eq] at hq
    have keep := (added_shape v p big room fresh_ state selection.2.1).2.2 i hi eq
    exact ⟨i,keep.1,hq⟩
  have known := before.1.known a ha q h
  obtain ⟨_,_,_,_,tree⟩ := before.2 a ha
  obtain ⟨base,x,card,row,rd,ptr,attached,off,owner,link,valid⟩ := marks a ha q h
  obtain ⟨newBase,at_,addr⟩ := saved _ (tree.base h) _ rd
  obtain ⟨kept,free⟩ := spare.spare _ (Finmap.mem_of_lookup_eq_some attached) off
  have origin : held.lookup (f q)=some row := by
    rw [same _ known]
    exact old _ _ owner
  obtain ⟨u,hit,keep⟩ := plant.preserve origin
  obtain ⟨_,_,stamp⟩ := init
  have diff : f q≠f p := fun e => ne (out.cells.injective (current.1.1.known _ hi _ hq)
    (live_tickets _ _ in_) e)
  have key : z.lookup (d'.base q)=some newBase := by rw [current.2 a ha q h];exact at_
  refine ⟨newBase,x,card,u,key,addr.trans ptr,kept.trans attached,free,
    (stamp.outside diff).trans hit,link.trans (keep 4 (by decide)).symm,?_⟩
  rw [keep 2 (by decide),valid]
  exact ⟨fun e => live.symm ▸ Finset.mem_insert_of_mem e,fun e => (alive e).elim⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
