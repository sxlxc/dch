module

public import DCH.Hull.ChartSlotGroveSeparation
import Mathlib.Tactic

/-! The lower Replace leaves the second merger resident and delivers its actual packet for the extractor Replace. -/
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

open JoinDelete.Physical.ForkPath.Borrowed.Compact (Clean)

theorem pending_live (pending : Dormant v L w) (hi : i∈v.pair.issued.ownedRows) : i∈L.keys := by
  obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (v.pair.owned_live _ hi)
  have eq := pending.records _ hi 0 (.inl (by decide))
  exact Merger.Physical.SharedHandle.Retained.read_live (eq.trans (Option.map_eq_some_iff.mpr ⟨_,rd,rfl⟩))

theorem lower_copy (pending : Dormant v s.heap w) (run : Lower v s t skipped loc)
    (hi : i∈v.pair.issued.ownedRows) (off : i∉v.pair.fork.lowerCache.rows) :
    t.heap.lookup i=s.heap.lookup i := run.frame i (pending_live pending hi) off

theorem lower_public (pending : Dormant v s.heap w) (run : Lower v s t skipped loc)
    (hi : i∈(v.pair.fork.lower++v.pair.fork.upper).map Merger.Physical.Cell.addr) :
    t.heap.lookup i=s.heap.lookup i :=
  lower_copy pending run (List.mem_append_right _ hi)
    (fun h => v.pair.fork.cacheApart (List.mem_append_left _ h) hi)

theorem lower_upper (pending : Dormant v s.heap w) (run : Lower v s t skipped loc)
    (hi : i∈v.pair.fork.upperCache.rows) :
    Wire.word t.heap i=Wire.word s.heap i := by
  funext f
  rw [Wire.word,FingerTree.Code.read,lower_copy pending run (v.pair.private_ (List.mem_append_right _ hi))
    (fun mem => v.pair.fork.cacheSeparate mem hi)]
  rfl

open SingletonEdit.Upper (side)

theorem upper_ready (pending : Dormant v s.heap w) (run : Lower v s t skipped loc) :
    let c := v.pair.fork.upperCache
    Merger.Physical.SharedHandle.Creation.Ready ⟨c.regs,t.heap⟩
      (side v.lines) v.pair.fork.topDir c.l c.r c.a c.b c.entries := by
  let c := v.pair.fork.upperCache
  refine Wire.ready_read pending.upper_ready
    (fun _ hi f _ _ _ => congrFun (lower_upper pending run hi) f) ?_
  intro z hz f _
  have base := v.upper_bases z hz
  have mem : z.point∈v.lines := by
    have hit := List.mem_map_of_mem (f:=Merger.Physical.Cell.point) hz
    rw [List.map_append,pending.upper_ready.left,pending.upper_ready.right] at hit
    change z.point∈UpperChain v.lines++UpperChain ∅ at hit
    rw [SingletonEdit.Upper.empty,List.append_nil] at hit
    exact upperVertices_subset _ (mem_upperChain.mp hit)
  have live : d.base z.point∈v.prior.keys := (Finset.mem_union.mp mem).elim v.lhs.base v.rhs.base
  obtain ⟨row,lk,_⟩ := (Merger.Physical.SharedHandle.Retained.payload_old pending.upper_ready hz).2
  have safe : z.base∉v.pair.fork.lowerCache.rows := by
    rw [base]
    exact fun hi => v.pair.fresh_ _ (v.pair.private_ (List.mem_append_left _ hi)) live
  rw [Wire.word,FingerTree.Code.read,run.frame _ (Finmap.mem_of_lookup_eq_some lk) safe]
  rfl

theorem upper_clean (pending : Dormant v s.heap w) (run : Lower v s t skipped loc) :
    Clean t.heap (side v.lines) (locate v.pair.fork.upperCache.entries) := by
  intro a ha hidden
  obtain ⟨e,he,_,at_⟩ := Wire.handle_mem pending.upper_ready ha
  have member : locate v.pair.fork.upperCache.entries a∈v.pair.fork.upperCache.rows :=
    List.mem_append_right _ (by rw [at_];exact List.mem_map_of_mem he)
  exact (congrFun (lower_upper pending run member) _).trans (pending.upper_clean a ha hidden)

theorem lower_packet (run : Lower v s t skipped loc) :
    Packet d t.heap (packet v.lines p) (t.reg 0) := by
  obtain ⟨_,_,out⟩ := run.outcome
  obtain ⟨_,_,_,transfer,_⟩ := out.resident
  have out_ := transfer.packet
  change Packet d t.heap (v.before.report (v.before.replace v.side p (packet v.chosen.lines p)))
    (t.reg 0) at out_
  rw [v.lower.2.1,v.lower.2.2.2.2] at out_
  exact out_

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
