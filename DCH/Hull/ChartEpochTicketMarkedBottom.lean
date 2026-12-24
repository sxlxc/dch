module

public import DCH.Hull.ChartEpochTicketGrove
public import DCH.Hull.ChartEpochTicketCoveredBottom
import Mathlib.Tactic

/-! Prepare the primary rank-zero deletion with all ranked merger trees surviving into the journal interpreter. -/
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

set_option maxRecDepth 4096 in
theorem Serving.begin_retirement {keep fresh : BlockImage j → Prop}
    (old : Serving a s h c f A) (stored : bank.Housed a ⟨s.extra,h⟩ c f A keep)
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame) (p : Point)
    (big : 256≤j) (live : p∈a.data.live) (arg : Argument s p)
    (miss alt : Routine 37 6) (rule : Retiring a p big live keep fresh) (bottom : Owner.rankZero a p live) :
    let b := (a.erase p big live).ret
    let plan := emitErase a p big live
    ∃r after,(handoff wires.erase (bank.branchCases miss alt)).Runs s r
      (Epoch.Registry.rate*(j+1)+8*j+157) (s.size+5) ∧
      r.heap=after ∪ frame ∧ after.Disjoint frame ∧
      Prepared b a.data.idx plan.journal.ret r after c f A fresh ∧
      LocalIndex c after f a.data.idx (r.extra (operand 105 2)) A ∧
      c.space after f≤c.space h f+5 := by
  obtain ⟨scope,prior⟩ := stored
  obtain ⟨r,after,go,heap,sep,kept,image,same⟩ := prior.erase_bottom eq dis p big live arg miss alt rule bottom
  have read : Preserves A.rows after := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,protect,_⟩ := image.queue
    exact protect.read
  have index : LocalIndex c after f a.data.idx (r.extra (operand 105 2)) A := by
    rw [protected_operands kept 2];exact old.index.move old.read read same
  exact ⟨r,after,go,heap,sep,index.prepare image ((protected_operands kept 1).trans old.root),
    index,prior.equipped.growth eq heap sep image.joint.live go.output_size⟩

set_option maxRecDepth 4096 in
theorem Marked.begin_bottom (old : Marked a s h c f A (Mixed.forest a))
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame) (p : Point)
    (big : 256≤j) (live : p∈a.data.live) (arg : Argument s p)
    (alt : Routine 37 6) (bottom : Owner.rankZero a p live) :
    let b := (a.erase p big live).ret
    let plan := emitErase a p big live
    ∃r after,(handoff wires.erase (bank.branchWith alt)).Runs s r
      (Epoch.Registry.rate*(j+1)+8*j+157) (s.size+5) ∧
      r.heap=after ∪ frame ∧ after.Disjoint frame ∧
      Prepared b a.data.idx plan.journal.ret r after c f A (BlockImage.satisfies (Mixed.forest b)) ∧
      LocalIndex c after f a.data.idx (r.extra (operand 105 2)) A ∧
      c.space after f≤c.space h f+5 :=
  old.serving.begin_retirement old.stored eq dis p big live arg retireTicket alt
    (.original a p big live) bottom

end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
