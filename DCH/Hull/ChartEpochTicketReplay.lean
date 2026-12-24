module

public import DCH.Hull.ChartEpochTicketPlan
import Mathlib.Tactic

/-! Recover the publication entry at any split of the journal physically emitted by a tagged insertion or deletion. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}


open Buckets (Config Fleet Archive)
open Buckets.Renew
open Buckets.Renew.JournalAdapter (operand localStore Work Preserved duration multiplier)
open Buckets.Batch (atExtra)
open Slot.Primary.Lift
open Sentinels.Symbolic (Report)
open Sentinels.Symbolic.RecordKeys
open BucketMemory.Native.Historical (Preserves)
namespace Terminal

variable {a : State hs baseHeap j} {s t : Work 105} {h frame : Rows 6} {c : Config}
  {f : Fleet} {idx : Buckets.Epoch} {cs : List SCall} {cmd : SCall}
  {ids : List ℕ} {rs : List Sentinels.Symbolic.Report}

open BucketMemory.Native (roomPeak roomCost)
variable {l : ℕ}

variable {A : ArchiveRows} {k : Rows 6} {g : Fleet} {p : Point}
  {fb : Sentinels.Symbolic.RecordKeys.Row} {side : Word}

open Maintenance Perturb Filter
variable {η : ℝ}

variable {pre tail : List SCall}

set_option maxRecDepth 4096 in
theorem erase_entry (a : State hs baseHeap j) (p : Point) (big : 256≤j) (live : p∈a.data.live)
    (cut : (emitErase a p big live).journal.ret=pre++(.publish ids rs::tail)) :
    let b := (a.erase p big live).ret
    let initial := (batch b a.data.idx pre).ret.data
    ∀ᶠ η in PositiveLimit,Nonempty
      (PublicationEntry baseHeap.toVerticalHeap b.book.decode b.book.tag j initial ids rs η) := by
  obtain ⟨n,ps,sc,cs,tm,prim,eq,tr,_⟩ := a.data.history
  cases n with | mk frame tree valid safe =>
    dsimp only at eq
    subst frame
    let k := checkedRun (a.data.hit p) (a.data.LiveHit p) (a.data.actual_hit p live)
    let z := a.data.frame.erase k.ret.1.1 k.ret.1.2 k.ret.2.1 k.ret.2.2.1 big Rebuild.logBudget_mono
    have step := SymbolicTrace.erase tr k.ret.1.1 k.ret.1.2 k.ret.2.1 k.ret.2.2.1 big Rebuild.logBudget_mono
    have split_ : sc++z.data.symbolic a.book.tag=(sc++pre)++(.publish ids rs::tail) := by
      rw [List.append_assoc,←cut,←(z.data.emit_ok a.book.tag).1];rfl
    have replay := step.at_publication split_ big base_mono
    have state := (symbolic_append baseHeap.toVerticalHeap a.book.decode a.book.tag j
      (Sentinels.Symbolic.empty baseHeap.toVerticalHeap) sc pre).1
    rw [tr.index] at state
    dsimp only at replay
    rw [state] at replay
    exact replay

set_option maxRecDepth 4096 in
theorem add_entry (a : State hs baseHeap j) (p : Point) (big : 256≤j) (room fresh)
    (cut : (emitAdd a p big room fresh).journal.ret=pre++(.publish ids rs::tail)) :
    let b := (a.add p big room fresh).ret
    let initial := (batch b a.data.idx pre).ret.data
    ∀ᶠ η in PositiveLimit,Nonempty
      (PublicationEntry baseHeap.toVerticalHeap b.book.decode b.book.tag j initial ids rs η) := by
  let B := (a.book.intern p).ret
  let s := a.data.rebase (a.book.intern_ok p).1
  obtain ⟨n,ps,sc,cs,tm,prim,eq,tr,_⟩ := s.history
  cases n with | mk frame tree valid safe =>
    dsimp only at eq
    subst frame
    let z := s.frame.add p big room fresh
    have step := SymbolicTrace.add tr p big room fresh (B.named (a.book.intern_ok p).2.1).2
    have split_ : sc++z.data.symbolic B.tag=(sc++pre)++(.publish ids rs::tail) := by
      rw [List.append_assoc,←cut,←(z.data.emit_ok B.tag).1];rfl
    have replay := step.at_publication split_ big base_mono
    have state := (symbolic_append baseHeap.toVerticalHeap B.decode B.tag j
      (Sentinels.Symbolic.empty baseHeap.toVerticalHeap) sc pre).1
    rw [tr.index] at state
    dsimp only at replay
    rw [state] at replay
    exact replay

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
