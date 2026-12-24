module

public import DCH.Hull.ChartEpochTicketTerminal
import Mathlib.Tactic

/-! A command with present endpoints proceeds from the journal head through dispatch, endpoint searches and publication. The returned state includes the still executable journal tail and the current query layer. -/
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

variable {N M : ℕ}

theorem Prepared.layer {keep : BlockImage j → Prop} (old : Prepared a idx cs s h c f A keep) :
    Layer mutableBase j idx a.book.tag (Arena.project h) c.root := by
  obtain ⟨_,_,_,archive,_⟩ := old.data
  have lay := archive.index.layer
  rw [old.registry.naming.1,old.registry.naming.2.2] at lay
  exact lay

set_option maxRecDepth 4096 in
theorem Prepared.renew {keep : BlockImage j → Prop} (old : Prepared a idx (.publish ids rs::cs) s h c f A keep)
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (eq : s.heap=h ∪ frame) (apart : h.Disjoint frame) (flag : machine.Guard s)
    (big : 256≤j) (legal : Buckets.Stream.Legal c idx ids a.book.tag rs) (found : Buckets.Renew.Available c idx rs) :
    let cmd := Sentinels.Symbolic.Call.publish ids rs
    let out := one a idx cmd
    ∃i r t b e time after,
      let d := atExtra c e
      let cost := duration N M c idx rs time
      let peak := maximum c idx h f ids rs+frame.keys.card
      s.extra machine.cursor=.ptr i ∧ h.lookup i=some r ∧ decide (r 1=.nil)=Driver.kind cmd ∧
      (machine.callee cmd).Runs (machine.loaded s i r) t cost peak ∧
      (Routine.seq (port 0) (machine.fetch.code (port 0)) machine.dispatch).Runs s t (cost+14) peak ∧
      t.heap=after ∪ frame ∧ after.Disjoint frame ∧
      t.extra machine.cursor=r 0 ∧ Prepared a out.ret.data cs t after d b A keep ∧
      d.step h after f b out.ret.data.db ∧ t.extra (operand 105 2)=s.extra (operand 105 2) ∧
      (∀src fb, A.fallback=some fb → rs=[] → Buckets.Support.Catalog c src idx fb →
        Buckets.Support.Catalog d src out.ret.data fb) ∧
      cost+d.potential b out.ret.data≤
        c.potential f idx+allowance M c idx ids a.book.tag rs+work N M c idx rs+72 ∧
      d.space after b≤c.space h f+7*(ids.length+Buckets.Stream.count rs) ∧
      cost+d.potential b out.ret.data≤
        c.potential f idx+allowance M c idx ids a.book.tag rs+JournalAdapter.multiplier N M*out.time := by
  obtain ⟨i,r,q,fb,ptr,rd,cut,archive,ready,args,tail,shift⟩ := old.start
  obtain ⟨tags,decode,level⟩ := old.registry.naming
  have born := args.2.2
  rw [tags] at born
  obtain ⟨t,b,e,time,after,call,full,heap,sep,stay,side,done,_,next,_,paid⟩ :=
    JournalAdapter.command_runs limit compareTime a decode tags level cursor temp.remove s eq apart
      flag archive big ready old.root ptr rd args.1 legal found args.2.1 born
  have project := JournalAdapter.project a decode tags level idx ids rs
  have step := done.result.transition
  have state := done.result.state
  have stable := done.result.ready
  rw [project] at step state stable
  refine ⟨i,r,t,b,e,time,after,ptr,rd,?_,call,full,heap,sep,next,
    ⟨shift.refresh (kept stay) step state.index.valid state.index.distinct,done.root,q,fb,cut,state,stable,?_⟩,
    step,side,?_,?_,done.result.space,paid⟩
  · simp [args.1,Driver.kind]
  · change ReadyQueue _ _ _ (t.extra (JournalAdapter.driver cursor temp.remove).cursor) _
    rw [next]
    exact tail.retag ⟨rfl,fun _ hi => ⟨hi,rfl⟩⟩
  · intro src row eq empty cat
    cases Option.some.inj (cut.symm.trans eq)
    subst rs
    have transferred := done.result.catalog src cat (by trivial)
    rw [project] at transferred
    exact transferred
  · have direct := done.paid
    rw [project] at direct
    unfold duration
    omega

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
