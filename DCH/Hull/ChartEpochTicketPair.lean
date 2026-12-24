module

public import DCH.Hull.ChartEpochTicketCut
import Mathlib.Tactic

/-! Run publication and deletion in the same loop, recover the original frame and restore the active query index. -/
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

local notation "navTime" => NavigationCompare.clock
local notation "keyTime" => PageKeyMachine.clock

set_option maxRecDepth 4096 in
theorem Prepared.retire_erase_with {keep : BlockImage j → Prop} (old : Prepared a idx [.publish [l] [],.erase l] s h c f A keep)
    (index : LocalIndex c h f idx (s.extra (operand 105 2)) A)
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame) (big : 256≤j)
    (legal : Buckets.Stream.Legal c idx [l] a.book.tag [])
    (last : a.data.idx=(batch a idx [.publish [l] [],.erase l]).ret.data) :
    ∃t k g e n,
      let d := atExtra c e
      finish.Runs s t n (c.space h f+retireRoom j+frame.keys.card+reserve j) ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧ Serving a t k d g A ∧
      bank.Housed a ⟨t.extra,k⟩ d g A keep ∧ t.extra machine.cursor=.nil ∧
      Layer mutableBase j a.data.idx a.book.tag (Arena.project k) c.root ∧
      d.space k g≤c.space h f+7 ∧
      n+d.potential g a.data.idx≤c.potential f idx+retirePrice j+charge j+248 := by
  obtain ⟨v,init_,start,priv,flag⟩ := machine.flag_runs s
  have local_ : LocalIndex c h f idx (v.extra (operand 105 2)) A := by rw [priv];exact index
  obtain ⟨i,r,u,m,e,n,after,ptr,rd,kind,call,heap,apart,next,here,space,paid⟩ :=
    (old.transfer priv).retire local_ (start.trans eq) dis flag big legal
  let mid := (one a idx (.publish [l] [])).ret.data
  have end_ : a.data.idx=(batch a mid [.erase l]).ret.data := last
  obtain ⟨t,k,g,w,run,out,sep,ready,step,side,less,fee⟩ := next.erase_checked heap apart end_
  have both := (run.prepend init_ flag ptr rd kind call).runs
  have full := Routine.seq_runs (port 0) both (resume_runs wires t)
  have cap := old.room eq
  have room := call.output_size
  have sz := both.output_size
  obtain ⟨active,stop⟩ := ready.registry.resume_with
  have same (i : Fin 7) := resumed.keep wires t (operand 105 i)
    (JournalAdapter.separated i (Fin.natAdd 39 (65 : Fin 66)))
  refine ⟨_,k,g,e,_,full.mono le_rfl (by omega),out,sep,
    ⟨active.active,(same 1).trans ready.root,?_⟩,active,stop,ready.layer,less.trans space,?_⟩
  · have dest : a.data.idx=Buckets.discard (atExtra c e) mid l := by
      rw [end_,Buckets.discard,next.registry.naming.2.1];rfl
    have dense_ := dense a
    rw [dest] at step dense_
    rw [same 2,side,dest]
    exact here.erase step dense_
  · omega

theorem Prepared.retire_erase (old : Prepared a idx [.publish [l] [],.erase l] s h c f A)
    (index : LocalIndex c h f idx (s.extra (operand 105 2)) A)
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame) (big : 256≤j)
    (legal : Buckets.Stream.Legal c idx [l] a.book.tag [])
    (last : a.data.idx=(batch a idx [.publish [l] [],.erase l]).ret.data) :
    ∃t k g e n,
      let d := atExtra c e
      finish.Runs s t n (c.space h f+retireRoom j+frame.keys.card+reserve j) ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧ Serving a t k d g A ∧ t.extra machine.cursor=.nil ∧
      Layer mutableBase j a.data.idx a.book.tag (Arena.project k) c.root ∧
      d.space k g≤c.space h f+7 ∧
      n+d.potential g a.data.idx≤c.potential f idx+retirePrice j+charge j+248 := by
  obtain ⟨t,k,g,e,n,run,heap,apart,ready,_,finish⟩ :=
    old.retire_erase_with index eq dis big legal last
  exact ⟨t,k,g,e,n,run,heap,apart,ready,finish⟩

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
