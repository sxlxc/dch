module

public import DCH.Hull.ChartEpochTicketReserve
public import DCH.Hull.ChartEpochIteration
public import DCH.Hull.ChartEpochTicketDensity
import Mathlib.Tactic

/-! The last external erase restores the query layer and the primary bank. Its peak and potential bounds include the two loop tests, dispatch, return and local reset. -/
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

variable {A : ArchiveRows}
variable {a : State hs baseHeap j} {s t : Work 105} {h frame : Rows 6} {c : Config}
  {f : Fleet} {idx : Buckets.Epoch} {cs : List SCall} {cmd : SCall}
  {ids : List ℕ} {rs : List Sentinels.Symbolic.Report}

open BucketMemory.Native (roomPeak roomCost)
variable {l : ℕ}

set_option maxRecDepth 4096 in
theorem Prepared.erase_checked {keep : BlockImage j → Prop} (old : Prepared a idx [.erase l] s h c f A keep)
    (eq : s.heap=h ∪ frame) (apart : h.Disjoint frame)
    (last : a.data.idx=(batch a idx [.erase l]).ret.data) :
    ∃t k g n,machine.Checked s t n (s.size+reserve j) ∧ t.heap=k ∪ frame ∧
      k.Disjoint frame ∧ Prepared a a.data.idx [] t k c g A keep ∧
      c.step h k f g a.data.idx.db ∧ t.extra (operand 105 2)=s.extra (operand 105 2) ∧
      c.space k g≤c.space h f ∧
      n+c.potential g a.data.idx≤c.potential f idx+charge j+225 := by
  obtain ⟨v,init_,start,priv,flag⟩ := machine.flag_runs s
  have ready := old.transfer priv
  obtain ⟨i,row,t,k,g,n,ptr,rd,kind,go,_,heap,dis,_,left,step,keep,space,paid⟩ :=
    ready.discard (start.trans eq) apart flag (.inr (final_dense a idx _ last))
  have run := machine.fetch_runs v ptr (by
    rw [start,eq,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd)];exact rd)
  have branch := machine.dispatch_runs flag kind go
  obtain ⟨u,tail,mem,regs,active⟩ := machine.flag_runs t
  have body_ := Routine.seq_runs (port 0) run (Routine.seq_runs (port 0) branch tail)
  have stop := active.test
  have done : u.extra machine.cursor=.nil := by rw [regs];exact left.empty
  simp only [done,ne_eq,not_true_eq_false,decide_false] at stop
  have yes := flag.test
  simp only [ptr,ne_eq,reduceCtorEq,not_false_eq_true,decide_true] at yes
  have loop := Routine.while_step (reg:=port 0) yes body_ (Routine.while_done stop)
  have size : v.size=s.size := congrArg (fun h => h.keys.card) start
  have back : u.size=t.size := congrArg (fun h => h.keys.card) mem
  have peak := go.output_size
  have end_ : a.data.idx=(one a idx (.erase l)).ret.data := last
  obtain ⟨limit,cost⟩ := old.allow l
  refine ⟨u,k,g,n+27,⟨v,_,init_,loop.mono le_rfl (by omega),by omega,by omega⟩,mem.trans heap,dis,?_,?_,?_,space,?_⟩
  · rw [end_];exact left.transfer regs
  · rw [end_];exact step
  · rw [regs,keep,priv]
  · rw [end_];omega

theorem Prepared.erase_last (old : Prepared a idx [.erase l] s h c f A)
    (eq : s.heap=h ∪ frame) (apart : h.Disjoint frame)
    (last : a.data.idx=(batch a idx [.erase l]).ret.data) :
    ∃t k g n,machine.program.Runs s t n (s.size+reserve j) ∧ t.heap=k ∪ frame ∧
      k.Disjoint frame ∧ Prepared a a.data.idx [] t k c g A ∧
      c.step h k f g a.data.idx.db ∧ t.extra (operand 105 2)=s.extra (operand 105 2) ∧
      c.space k g≤c.space h f ∧
      n+c.potential g a.data.idx≤c.potential f idx+charge j+225 := by
  obtain ⟨u,k,g,n,run,rest⟩ := old.erase_checked eq apart last
  exact ⟨u,k,g,n,run.runs,rest⟩

def finish := Routine.seq (port 0) machine.program (resume wires).code

set_option maxRecDepth 4096 in
theorem Prepared.finish_erase (old : Prepared a idx [.erase l] s h c f A)
    (eq : s.heap=h ∪ frame) (apart : h.Disjoint frame)
    (last : a.data.idx=(batch a idx [.erase l]).ret.data) :
    ∃t k g n,finish.Runs s t n (s.size+reserve j) ∧ t.heap=k ∪ frame ∧
      k.Disjoint frame ∧ bank.Active a ⟨t.extra,k⟩ c g A ∧ t.extra machine.cursor=.nil ∧
      Layer mutableBase j a.data.idx a.book.tag (Arena.project k) c.root ∧
      c.step h k f g a.data.idx.db ∧ t.extra (operand 105 1)=c.root ∧
      t.extra (operand 105 2)=s.extra (operand 105 2) ∧ c.space k g≤c.space h f ∧
      n+c.potential g a.data.idx≤c.potential f idx+charge j+227 := by
  obtain ⟨u,k,g,n,run,heap,dis,done,step,keep,space,paid⟩ := old.erase_last eq apart last
  obtain ⟨again,stop⟩ := done.registry.resume
  have full := Routine.seq_runs (port 0) run (resume_runs wires u)
  have same (i : Fin 7) := resumed.keep wires u (operand 105 i)
    (JournalAdapter.separated i (Fin.natAdd 39 (65 : Fin 66)))
  exact ⟨_,_,_,_,full.mono le_rfl (max_le le_rfl run.output_size),heap,dis,
    again,stop,done.layer,step,(same 1).trans done.root,(same 2).trans keep,space,by omega⟩

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
