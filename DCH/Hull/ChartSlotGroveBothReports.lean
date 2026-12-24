module

public import DCH.Hull.ChartSlotGroveActiveLevels
import Mathlib.Tactic

/-! The output rows of the two actual Replace executions are disjoint from each other, both old threads, and every untouched caller row. -/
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

theorem lower_piece (low : Lower v s t skipped loc) : ∃X,Piece d t.heap report_ (t.reg 0) X loc := by
  obtain ⟨_,_,out⟩ := low.outcome
  obtain ⟨_,_,_,send,_⟩ := out.resident
  obtain ⟨_,X,_,_,front,chain,order,refs,_⟩ := send.contents
  rw [v.lower.2.1,v.lower.2.2.2.2] at order
  exact ⟨X,front,chain,order,fun _ hi => (refs _ hi).1,fun _ hi => (refs _ hi).2⟩

theorem upper_piece (high : Upper v b u name) : ∃X,Piece d u.heap report_ (u.reg 0) X name := by
  obtain ⟨_,_,out⟩ := high.outcome
  obtain ⟨_,_,_,send,_⟩ := out.resident
  obtain ⟨_,X,_,_,front,chain,order,refs,_⟩ := send.contents
  rw [(extractor v.hit).2.1,(extractor v.hit).2.2.2.2] at order
  exact ⟨X,front,chain,order,fun _ hi => (refs _ hi).1,fun _ hi => (refs _ hi).2⟩

theorem lower_disjoint (old : Dormant v s.heap w) (low : Lower v s t skipped loc)
    (part : Piece d t.heap report_ (t.reg 0) X loc)
    (hi : i∈X.map Merger.Physical.Cell.addr) :
    i∉v.pair.fork.upperCache.rows := by
  intro hit
  have known := pending_live old (v.pair.private_ (List.mem_append_right _ hit))
  exact v.pair.fork.cacheSeparate ((low.owned X part.front part.chain i hi).resolve_left
    (not_not.mpr known)) hit

theorem lower_through (old : Dormant v s.heap w) (low : Lower v s t skipped loc)
    (heap : b.heap=t.heap) (high : Upper v b u name)
    (part : Piece d t.heap report_ (t.reg 0) X loc) :
    Piece d u.heap report_ (t.reg 0) X loc := by
  have copy {i : ℕ} (hi : i∈t.heap.keys) (avoid : i∉v.pair.fork.upperCache.rows) :
      ∀f,Wire.word u.heap i f=Wire.word t.heap i f := by
    have current : i∈b.heap.keys := by rw [heap];exact hi
    intro f
    rw [Wire.word,FingerTree.Code.read,high.frame _ current avoid,heap];rfl
  refine part.move (fun i hi => copy (part.chain.live _ hi) (lower_disjoint old low part hi)) ?_
  intro x hx f _
  have hit : x.point∈report_ := by rw [←part.order];exact List.mem_map_of_mem hx
  obtain ⟨_,lk,_⟩ := (Merger.Physical.SourceSplice.Chain.hasPayload part.chain hx).2
  have off := base_away v (packet_source hit).1 (part.base _ hx)
  exact copy (Finmap.mem_of_lookup_eq_some lk) (fun m => off (List.mem_append_right _ m)) f

def shield (v : Layer hs ranks d p H) (s : Store 16 9) (i : ℕ) :=
  i∈s.heap.keys ∧ i∉sleeping v

theorem shield_prior (old : Dormant v s.heap w) (hi : i∈publicNodes v) : shield v s i :=
  ⟨pending_live old (categories v hi).1,(categories v hi).2⟩

structure Reports (v : Layer hs ranks d p H) (w : Word) (s u : Store 16 9)
    (X Y : List Merger.Physical.Cell) (loc name : Point → ℕ) : Prop where
  saved : Carry v w (head X) u
  low : Piece d u.heap (packet v.lines p) (head X) X loc
  high : Piece d u.heap (packet v.lines p) (u.reg 0) Y name
  fresh : ∀i,shield v s i → i∉X.map Merger.Physical.Cell.addr++Y.map Merger.Physical.Cell.addr
  apart : (X.map Merger.Physical.Cell.addr).Disjoint (Y.map Merger.Physical.Cell.addr)

theorem Resolved.reports (res : Resolved v w s u skipped) : ∃X Y loc name,Reports v w s u X Y loc name := by
  obtain ⟨t,b,loc,name,low,heap,high,saved⟩ := res.results
  obtain ⟨X,left⟩ := lower_piece low
  obtain ⟨Y,right⟩ := upper_piece high
  have picked := lower_through res.old low heap high left
  have fresh {i} (hi : i∈t.heap.keys) (off : i∉v.pair.fork.upperCache.rows)
      (hit : i∈Y.map Merger.Physical.Cell.addr) : False := by
    have live : i∈b.heap.keys := by rw [heap];exact hi
    exact (high.owned Y right.front right.chain i hit).elim (fun n => n live) off
  refine ⟨X,Y,loc,name,?_,?_,right,?_,fun i a => fresh (left.chain.live i a) (lower_disjoint res.old low left a)⟩
  · rw [←left.front];exact saved
  · rw [←left.front];exact picked
  · rintro i ⟨live,off⟩ mem
    have avoid : i∉v.pair.fork.lowerCache.rows := fun hit => off (List.mem_append_left _ hit)
    rcases List.mem_append.mp mem with a|h
    · exact (low.owned X left.front left.chain i a).elim (fun n => n live) avoid
    obtain ⟨r,lk⟩ := Finmap.mem_iff.mp live
    exact fresh (Finmap.mem_of_lookup_eq_some ((low.frame _ live avoid).trans lk))
      (fun hit => off (List.mem_append_right _ hit)) h

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
