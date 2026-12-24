module

public import DCH.Hull.ChartEpochTicketServing
public import DCH.Hull.ChartEpochTicketFinal
public import DCH.Hull.ChartSlotOwnerPinSoloComplete
import Mathlib.Tactic

/-! A hidden deletion from entry to return with the same active query representation on both ends. The bound includes the potentially rebuilding resident edit. -/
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

theorem protected_operands (kept : ∀i,(∀l,bank.saved l≠i) → wires.Outside i →
    i≠wires.header.live → i≠wires.header.points → i≠wires.header.arena → t.extra i=s.extra i)
    (i : Fin 7) : t.extra (operand 105 i)=s.extra (operand 105 i) := by
  have gap (l : Fin 66) : operand 105 i≠Scratch.io layout l :=
    JournalAdapter.separated i (Fin.natAdd 39 l)
  exact kept _ (fun l => (gap (Fin.castAdd 27 l)).symm)
    (fun l => (gap ⟨39+l.val,by omega⟩).symm) (gap 63) (gap 64) (gap 65)

set_option maxRecDepth 4096 in
theorem Serving.begin_choice (old : Serving a s h c f A)
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame) (p : Point)
    (big : 256≤j) (live : p∈a.data.live) (arg : Argument s p)
    (alt : Routine 37 6) (low : Visible a p live → Owner.rankZero a p live) :
    let b := (a.erase p big live).ret
    let plan := emitErase a p big live
    ∃r after,(handoff wires.erase (bank.branchWith alt)).Runs s r
      (Epoch.Registry.rate*(j+1)+8*j+157) (s.size+5) ∧
      r.heap=after ∪ frame ∧ after.Disjoint frame ∧
      Prepared b a.data.idx plan.journal.ret r after c f A ∧
      LocalIndex c after f a.data.idx (r.extra (operand 105 2)) A ∧
      c.space after f≤c.space h f+5 := by
  obtain ⟨scope,prior⟩ := old.active
  obtain ⟨r,after,go,heap,sep,kept,post⟩ := prior.erase_choice eq dis p big live arg alt (fun v => .inl (low v))
  rcases post with ⟨image,same,_⟩|high
  · have read : Preserves A.rows after := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,protect,_⟩ := image.queue
      exact protect.read
    have index : LocalIndex c after f a.data.idx (r.extra (operand 105 2)) A := by
      rw [protected_operands kept 2];exact old.index.move old.read read same
    exact ⟨r,after,go,heap,sep,index.prepare image ((protected_operands kept 1).trans old.root),
      index,prior.growth eq heap sep image.joint.live go.output_size⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,seen,_⟩ := high
    exact (seen.higher (low seen.seen)).elim

set_option maxRecDepth 4096 in
theorem Serving.begin_erase (old : Serving a s h c f A)
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame) (p : Point)
    (big : 256≤j) (live : p∈a.data.live) (arg : Argument s p)
    (low : Visible a p live → Owner.rankZero a p live) :
    let b := (a.erase p big live).ret
    let plan := emitErase a p big live
    ∃r after,(handoff wires.erase bank.branch).Runs s r
      (Epoch.Registry.rate*(j+1)+8*j+157) (s.size+5) ∧
      r.heap=after ∪ frame ∧ after.Disjoint frame ∧
      Prepared b a.data.idx plan.journal.ret r after c f A ∧
      LocalIndex c after f a.data.idx (r.extra (operand 105 2)) A ∧
      c.space after f≤c.space h f+5 :=
  old.begin_choice eq dis p big live arg (Owner.openOccurrence.code 0) low

def eraseWith (alt : Routine 37 6) :=
  Routine.seq (port 0) (handoff wires.erase (bank.branchWith alt)) finish

/-- A single routine for the hidden, leaf and singleton-side fork cases. -/
def erase := eraseWith Owner.Solo.complete

set_option maxRecDepth 4096 in
theorem Serving.hidden_choice (old : Serving a s h c f A)
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame) (p : Point)
    (big : 256≤j) (live : p∈a.data.live) (arg : Argument s p)
    (alt : Routine 37 6) (hidden : ¬Visible a p live) :
    let b := (a.erase p big live).ret
    ∃t k g n,(eraseWith alt).Runs s t n (s.size+5+reserve j) ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧ Serving b t k c g A ∧ t.extra machine.cursor=.nil ∧
      Layer mutableBase j b.data.idx b.book.tag (Arena.project k) c.root ∧
      c.space k g≤c.space h f+5 ∧
      n+c.potential g b.data.idx≤c.potential f a.data.idx+Epoch.Registry.rate*(j+1)+8*j+charge j+385 := by
  let b := (a.erase p big live).ret
  obtain ⟨r,after,go,heap,sep,entry,index,growth⟩ :=
    old.begin_choice eq dis p big live arg alt (fun vis => (hidden vis).elim)
  have journal := hidden_journal a p big live hidden
  rw [journal] at entry
  have idxEq : b.data.idx=(batch b a.data.idx [.erase (a.book.tag p)]).ret.data := by
    have id := (erase_exact a p big live).index
    unfold Journal.publish at id
    rw [journal] at id
    exact id
  obtain ⟨t,k,g,n,run,out,apart,active,stop,layer_,step,root,side,space,paid⟩ :=
    entry.finish_erase heap sep idxEq
  have full := Routine.seq_runs (port 0) go run
  have size := go.output_size
  refine ⟨t,k,g,_,full.mono le_rfl (by omega),out,apart,⟨active,root,?_⟩,stop,layer_,
    space.trans growth,?_⟩
  · have dest : b.data.idx=Buckets.discard c a.data.idx (a.book.tag p) := by
      rw [idxEq,Buckets.discard,entry.registry.naming.2.1];rfl
    have last := dense b
    change c.step after k f g b.data.idx.db at step
    change LocalIndex c k g b.data.idx _ _
    rw [dest] at step last
    rw [dest,side]
    exact index.erase step last
  · change n+c.potential g b.data.idx≤_ at paid
    dsimp only [b] at paid ⊢
    omega

set_option maxRecDepth 4096 in
theorem Serving.erase_hidden (old : Serving a s h c f A)
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame) (p : Point)
    (big : 256≤j) (live : p∈a.data.live) (arg : Argument s p)
    (hidden : ¬Visible a p live) :
    let b := (a.erase p big live).ret
    ∃t k g n,erase.Runs s t n (s.size+5+reserve j) ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧ Serving b t k c g A ∧ t.extra machine.cursor=.nil ∧
      Layer mutableBase j b.data.idx b.book.tag (Arena.project k) c.root ∧
      c.space k g≤c.space h f+5 ∧
      n+c.potential g b.data.idx≤c.potential f a.data.idx+Epoch.Registry.rate*(j+1)+8*j+charge j+385 :=
  old.hidden_choice eq dis p big live arg Owner.Solo.complete hidden

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
