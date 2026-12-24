module

public import DCH.Hull.ChartSlotGrovePortalLow
public import DCH.Hull.ChartSlotOwnerPins
import Mathlib.Tactic

/-! Separate the extractor handles from both output lists and recover the actual two lists from the saved report registers. -/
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


variable {Y E F : List Merger.Physical.Cell} {pt : Point}

open Merger.Physical.SharedHandle.Retained (read_live)

theorem upper_handle (old : Dormant v s.heap w) (low : Lower v s t skipped loc)
    (heap : b.heap=t.heap) (high : Upper v b u name)
    (left : Piece d t.heap report_ (t.reg 0) X loc)
    (right : Piece d u.heap report_ (u.reg 0) Y name)
    (hit : pt∈UpperChain (v.lines.erase p)) :
    MarkedHandle u.heap (name pt) v.pair.fork.topDir pt ∧
      (name pt∈s.heap.keys → name pt∈sleeping v) ∧ Isolated v X Y (name pt) := by
  have visible : pt∈((side v.lines).replace false p report_).visible := by
    rw [(extractor v.hit).2.1,SingletonEdit.Upper.visible]
    exact hit
  obtain ⟨handle,away,prior⟩ := high.handle (upper_ready old low) visible right.front right.chain
  refine ⟨handle,?_,?_,?_⟩
  · intro live
    by_cases first : name pt∈v.pair.fork.lowerCache.rows
    · exact List.mem_append_left _ first
    obtain ⟨r,rd⟩ := Finmap.mem_iff.mp live
    refine List.mem_append_right _ (prior ?_)
    rw [heap]
    exact Finmap.mem_of_lookup_eq_some ((low.frame _ live first).trans rd)
  · intro hi
    obtain ⟨live,off⟩ := shield_prior old hi
    obtain ⟨r,rd⟩ := Finmap.mem_iff.mp live
    have exists_ : name pt∈b.heap.keys := by
      rw [heap]
      exact Finmap.mem_of_lookup_eq_some ((low.frame _ live (fun h => off (List.mem_append_left _ h))).trans rd)
    exact off (List.mem_append_right _ (prior exists_))
  rw [List.map_append]
  intro both
  have hx := (List.mem_append.mp both).resolve_right away
  have live : name pt∈b.heap.keys := by rw [heap];exact left.chain.live _ hx
  exact lower_disjoint old low left hx (prior live)

theorem recovered {lo up : Point → ℕ}
    (old : Dormant v s.heap w) (low : Lower v s t skipped loc)
    (heap : b.heap=t.heap) (high : Upper v b u name)
    (carry : Carry v w (t.reg 0) u) (out : Reports v w s u X Y lo up) :
    Piece d t.heap report_ (t.reg 0) X loc ∧ Piece d u.heap report_ (u.reg 0) Y name := by
  obtain ⟨P,hp⟩ := lower_piece low
  obtain ⟨Q,hq⟩ := upper_piece high
  have prev := lower_through old low heap high hp
  have px := Lift.Owner.same_cells prev.chain out.low.chain
    (prev.front.symm.trans (carry.reply.symm.trans out.saved.reply)) (prev.order.trans out.low.order.symm)
  have qy := Lift.Owner.same_cells hq.chain out.high.chain
    (hq.front.symm.trans out.high.front) (hq.order.trans out.high.order.symm)
  exact ⟨px ▸ hp,qy ▸ hq⟩

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
