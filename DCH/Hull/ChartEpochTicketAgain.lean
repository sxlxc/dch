module

public import DCH.Hull.ChartEpochTicketAdopt
import Mathlib.Tactic

/-! Rebuild the navigation and protected queue invariants after a resident publication. The new directory can have different resident-page rows and a different symbolic name counter. -/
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

variable {d : Config} {base next q : Rows 6}

open Buckets (Routing)
open BucketMemory.Native.Historical (SideAt)

open Buckets.Seek.Up.Flat
open Buckets.PairPage (mask mask_lookup mask_keys)
variable {src dst : Buckets.Renew.Mem} {out : Buckets.Epoch}
  {e : Buckets.Batch.Extras} {M n fee : ℕ}
  {post : Config} {rep₀ : Sentinels.Symbolic.Report}

open Buckets.Renew.JournalAdapter (launch routed invoke invoke_runs)
open Buckets.Seek.Up.Flat.Feed (bootstrap work growth reserved)
local notation "navTime" => NavigationCompare.clock
local notation "keyTime" => PageKeyMachine.clock
variable {i : ℕ} {r : Driver.Row}

open Buckets.Seek.Up (Parent Layout)
variable {z : Parent} {tab : Layout} {cap : ℕ}

variable {B : ArchiveRows} {own rest : Rows 6}
open Buckets.First (retain recover extract)

variable {keep : BlockImage j → Prop}

theorem Isolated.localIndex (old : Isolated a idx cs s h c f B fb keep) :
    LocalIndex c h f idx (s.extra (operand 105 2)) B := by
  obtain ⟨own,rest,part,_,arc,small,stable,_⟩ := old.data
  rw [frozen,mask_keys] at small
  exact ⟨own,_,fb,arc,stable,by rw [part]; exact retain _ _,small,old.cut⟩

theorem rebuild (part : h=own ∪ rest) (apart : own.Disjoint rest)
    (arc : Archive c own f idx (frozen c f own) fb) (small : (frozen c f own).keys ⊆ B.rows.keys)
    (stable : Buckets.Stream.Stable c own f idx fb side)
    (step : (atExtra c e).step h k f g out.db)
    (state : Archive (atExtra c e) k g out (frozen c f own) fb)
    (tree : out.tree=idx.tree) :
    ∃base,k=base ∪ rest ∧ base.Disjoint rest ∧
      Archive (atExtra c e) base g out (frozen (atExtra c e) g base) fb ∧
      (frozen (atExtra c e) g base).keys ⊆ B.rows.keys ∧
      Buckets.Stream.Stable (atExtra c e) base g out fb side ∧
      Preserves (frozen c f own) (frozen (atExtra c e) g base) := by
  have keep : Preserves rest k := by
    intro i v rd
    exact (step.foreign arc.index.joint.live part apart i (Finmap.mem_of_lookup_eq_some rd)).1.trans rd
  obtain ⟨base,split_,free⟩ := extract keep
  have local_ := step.restrict arc.index.joint.live part apart split_ free
  have updated := restrict_archive arc local_ state state.endpoints tree
  obtain ⟨wide,read⟩ := widen updated
  refine ⟨base,split_,free,wide,?_,Buckets.Split.stable (stable.relabel e) local_ tree,read⟩
  rw [frozen,mask_keys] at small ⊢
  exact local_.frame.keys ▸ small

set_option maxHeartbeats 650000 in
set_option maxRecDepth 4096 in
theorem Isolated.renew (old : Isolated a idx (.publish ids rs::cs) s h c f B fb keep)
    (eq : s.heap=h ∪ frame) (apart : h.Disjoint frame) (flag : machine.Guard s)
    (root : s.extra (operand 105 1)=c.root)
    (big : 256≤j) (legal : Buckets.Stream.Legal c idx ids a.book.tag rs)
    (found : Buckets.Renew.Available c idx rs) :
    let cmd := Sentinels.Symbolic.Call.publish ids rs
    let out := one a idx cmd
    ∃i r t g e n k,
      let d := atExtra c e
      s.extra machine.cursor=.ptr i ∧ s.heap.lookup i=some r ∧ decide (r 1=.nil)=Driver.kind cmd ∧
      (machine.callee cmd).Runs (machine.loaded s i r) t n (maximum c idx h f ids rs+frame.keys.card) ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧
      t.extra (operand 105 1)=d.root ∧ Isolated a out.ret.data cs t k d g B fb keep ∧
      d.step h k f g out.ret.data.db ∧ t.extra (operand 105 2)=s.extra (operand 105 2) ∧
      d.space k g≤c.space h f+7*(ids.length+Buckets.Stream.count rs) ∧
      n+d.potential g out.ret.data≤c.potential f idx+
        allowance navTime c idx ids a.book.tag rs+JournalAdapter.multiplier keyTime navTime*out.time := by
  obtain ⟨own,rest,part,sep,arc,small,stable,i,r,ptr,look,args,tail⟩ := old.data
  have save : Preserves own h := by rw [part]; exact retain _ _
  have archive := Buckets.LeafPage.lift_archive arc save
  have ready := Buckets.Split.Log.extended stable save
  have rd := archive.reads i r look
  have shift := (old.registry.shift pointer ptr rd).1
  obtain ⟨tags,decode,level⟩ := old.registry.naming
  have born := args.2.2
  rw [tags] at born
  obtain ⟨t,g,e,time,k,call,_,heap,dis,stay,side_,done,_,next,_,paid⟩ :=
    JournalAdapter.command_runs rfl rfl a decode tags level cursor temp.remove s eq apart
      flag archive big ready root ptr rd args.1 legal found args.2.1 born
  have project := JournalAdapter.project a decode tags level idx ids rs
  have step := done.result.transition
  have state := done.result.state
  rw [project] at step state
  obtain ⟨prior,nav,_⟩ := next_state arc stable found
  have tree : (one a idx (.publish ids rs)).ret.data.tree=(Buckets.Stream.inserted c idx rs).tree := by
    rw [←project,←Buckets.Stream.actual_eq,Buckets.Payload.tree]
  obtain ⟨base,after,free,new,sub,st,read⟩ := rebuild part sep prior small nav step state tree
  refine ⟨i,r,t,g,e,_,k,ptr,?_,?_,call,heap,dis,done.root,
    ⟨shift.refresh (kept stay) step state.index.valid state.index.distinct,old.cut,
      base,rest,after,free,new,sub,?_,?_⟩,step,side_,done.result.space,paid⟩
  · rw [eq];exact retain h frame _ _ rd
  · simp [args.1,Driver.kind]
  · rw [side_];exact st
  · change ReadyQueue _ _ _ (t.extra (JournalAdapter.driver cursor temp.remove).cursor) _
    rw [next]
    exact (tail.more read).retag ⟨rfl,fun _ hi => ⟨hi,rfl⟩⟩

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
