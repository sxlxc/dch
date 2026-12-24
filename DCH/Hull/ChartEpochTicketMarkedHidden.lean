module

public import DCH.Hull.ChartEpochTicketGrove
public import DCH.Hull.ChartEpochTicketPostpone
import Mathlib.Tactic

/-! Through the complete hidden call and journal drain, carry an arbitrary property of the packed primary image. -/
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

variable {shape other : Shape j}

theorem Marked.imply (old : Marked a s h c f A shape)
    (step : ∀dir tab k H,shape dir tab k H → other dir tab k H) : Marked a s h c f A other := by
  obtain ⟨⟨scope,v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,entry,old,fixed,fleet,trees⟩,root,index⟩ := old
  exact ⟨⟨scope,v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,entry,old,fixed,fleet,
    step dir table x H trees⟩,root,index⟩

set_option maxRecDepth 4096 in
theorem Marked.begin_hidden (old : Marked a s h c f A shape)
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame) (p : Point)
    (big : 256≤j) (live : p∈a.data.live) (arg : Argument s p)
    (alt : Routine 37 6) (miss : ¬Visible a p live) :
    let b := (a.erase p big live).ret
    let plan := emitErase a p big live
    ∃r after,(handoff wires.erase (bank.branchWith alt)).Runs s r
      (Epoch.Registry.rate*(j+1)+55) (s.size+1) ∧
      r.heap=after ∪ frame ∧ after.Disjoint frame ∧
      Prepared b a.data.idx plan.journal.ret r after c f A (BlockImage.satisfies shape) ∧
      LocalIndex c after f a.data.idx (r.extra (operand 105 2)) A ∧
      c.space after f≤c.space h f+1 := by
  obtain ⟨scope,prior⟩ := old.stored
  obtain ⟨r,after,go,heap,sep,kept,image,same⟩ := prior.erase_hidden_with eq dis p big live arg alt miss
  have read : Preserves A.rows after := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,protect,_⟩ := image.queue
    exact protect.read
  have index : LocalIndex c after f a.data.idx (r.extra (operand 105 2)) A := by
    rw [protected_operands kept 2];exact old.index.move old.serving.read read same
  exact ⟨r,after,go,heap,sep,index.prepare image ((protected_operands kept 1).trans old.root),
    index,prior.equipped.growth eq heap sep image.joint.live go.output_size⟩

set_option maxRecDepth 4096 in
theorem Marked.postpone (old : Marked a s h c f A shape)
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame) (p : Point)
    (big : 256≤j) (live : p∈a.data.live) (arg : Argument s p)
    (alt : Routine 37 6) (hidden : ¬Visible a p live) :
    let b := (a.erase p big live).ret
    ∃t k g n,(eraseWith alt).Runs s t n (s.size+1+reserve j) ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧ Marked b t k c g A shape ∧ t.extra machine.cursor=.nil ∧
      Layer mutableBase j b.data.idx b.book.tag (Arena.project k) c.root ∧
      c.space k g≤c.space h f+1 ∧
      n+c.potential g b.data.idx≤c.potential f a.data.idx+Epoch.Registry.rate*(j+1)+charge j+283 := by
  let b := (a.erase p big live).ret
  obtain ⟨r,after,go,heap,sep,entry,index,growth⟩ :=
    old.begin_hidden eq dis p big live arg alt hidden
  have journal := hidden_journal a p big live hidden
  rw [journal] at entry
  have idxEq : b.data.idx=(batch b a.data.idx [.erase (a.book.tag p)]).ret.data := by
    have id := (erase_exact a p big live).index
    unfold Journal.publish at id
    rw [journal] at id
    exact id
  obtain ⟨u,k,g,n,run,out,apart,done_,step,side,space,paid⟩ :=
    entry.erase_checked heap sep idxEq
  obtain ⟨active,stop⟩ := done_.registry.resume_with
  have drain := Routine.seq_runs (port 0) run.runs (resume_runs wires u)
  have full := Routine.seq_runs (port 0) go drain
  have kept (i : Fin 7) := resumed.keep wires u (operand 105 i)
    (JournalAdapter.separated i (Fin.natAdd 39 (65 : Fin 66)))
  have size := go.output_size
  have end_ := run.runs.output_size
  refine ⟨_,k,g,_,full.mono le_rfl (by omega),out,apart,⟨active,(kept 1).trans done_.root,?_⟩,
    stop,done_.layer,space.trans growth,?_⟩
  · have dest : b.data.idx=Buckets.discard c a.data.idx (a.book.tag p) := by
      rw [idxEq,Buckets.discard,entry.registry.naming.2.1];rfl
    have last := dense b
    change c.step after k f g b.data.idx.db at step
    change LocalIndex c k g b.data.idx _ _
    rw [dest] at step last
    rw [dest,kept 2,side]
    exact index.erase step last
  · change n+c.potential g b.data.idx≤_ at paid
    dsimp only [b] at paid ⊢
    omega

end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
