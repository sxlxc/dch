module

public import DCH.Hull.ChartSlotOwnerPinSoloLookup
public import DCH.Hull.ChartEpochTicketContext
public import DCH.Hull.ChartEpochTicketCycle
import Mathlib.Tactic

/-! Check the publication and deletion in a single resident loop on the exact journal produced by the singleton replacement. -/
/-! Project the tagged history at every position in the linked queue. Endpoint availability is tested on the corresponding intermediate tree. -/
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


private theorem payload_cost {x y z prior middle final extra charge coefficient clock : ℕ}
    (paid : x+middle≤prior+extra+coefficient*clock)
    (cost : y+final≤middle+charge+225) (total : z=x+21+y+(1+1)) :
    z+final≤prior+extra+coefficient*clock+charge+248 := by omega

set_option maxRecDepth 4096 in
theorem Isolated.publish_erase_with {keep : BlockImage j → Prop} {unitCost : ℕ} (factor : JournalAdapter.multiplier keyTime navTime=unitCost)
    (old : Isolated a idx [.publish ids rs,.erase l] s h c f B fb keep)
    (eq : s.heap=h ∪ frame) (apart : h.Disjoint frame)
    (root : s.extra (operand 105 1)=c.root) (big : 256≤j)
    (history : Receipts a idx [.publish ids rs,.erase l])
    (found : Buckets.Renew.Available c idx rs)
    (last : a.data.idx=(batch a idx [.publish ids rs,.erase l]).ret.data) :
    let first := one a idx (.publish ids rs)
    let lines := ids.length+Buckets.Stream.count rs
    ∃t k d g w,finish.Runs s t w
        (c.space h f+residentRoom j lines first.time+frame.keys.card+reserve j) ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧ Serving a t k d g B ∧
      bank.Housed a ⟨t.extra,k⟩ d g B keep ∧
      t.extra machine.cursor=.nil ∧ Layer mutableBase j a.data.idx a.book.tag (Arena.project k) d.root ∧
      d.space k g≤c.space h f+7*lines ∧
      w+d.potential g a.data.idx≤c.potential f idx+
        allowance navTime c idx ids a.book.tag rs+unitCost*first.time+charge j+248 := by
  have legal := history.legal old.registry.forget
  obtain ⟨v,init_,start,priv,flag⟩ := machine.flag_runs s
  have nextRoot : v.extra (operand 105 1)=c.root := by rw [priv,root]
  obtain ⟨i,row,u,b,e,x,m,ptr,rd,kind,call,heap,dis,node,rdy,_,_,space,paid⟩ :=
    (old.transfer priv).renew (start.trans eq) apart flag nextRoot big legal found
  let mid := (one a idx (.publish ids rs)).ret.data
  have end_ : a.data.idx=(batch a mid [.erase l]).ret.data := last
  have index := rdy.localIndex
  have next := index.prepare rdy.registry node
  obtain ⟨t,k,g,y,run,out,sep,ready,step,side,less,fee⟩ := next.erase_checked heap dis end_
  have both := (run.prepend init_ flag ptr rd kind call).runs
  have full := Routine.seq_runs (port 0) both (resume_runs wires t)
  have before := resident_peak old.registry.forget ids rs
  have initial := (old.localIndex.prepare old.registry root).room eq
  have room := call.output_size
  have sz := both.output_size
  obtain ⟨active,stop⟩ := ready.registry.resume_with
  have same (i : Fin 7) := resumed.keep wires t (operand 105 i)
    (JournalAdapter.separated i (Fin.natAdd 39 (65 : Fin 66)))
  refine ⟨_,k,atExtra c e,g,_,full.mono le_rfl ?_,out,sep,
    ⟨active.active,(same 1).trans ready.root,?_⟩,active,stop,ready.layer,less.trans space,?_⟩
  · clear * - before initial room sz
    omega
  · have dest : a.data.idx=Buckets.discard (atExtra c e) mid l := by
      rw [end_,Buckets.discard,next.registry.naming.2.1];rfl
    have dense_ := dense a
    rw [dest] at step dense_
    rw [same 2,side,dest]
    exact index.erase step dense_
  · rw [factor] at paid
    exact payload_cost paid fee rfl


set_option maxRecDepth 4096 in
theorem Isolated.publish_erase {unitCost : ℕ} (factor : JournalAdapter.multiplier keyTime navTime=unitCost)
    (old : Isolated a idx [.publish ids rs,.erase l] s h c f B fb)
    (eq : s.heap=h ∪ frame) (apart : h.Disjoint frame)
    (root : s.extra (operand 105 1)=c.root) (big : 256≤j)
    (history : Receipts a idx [.publish ids rs,.erase l])
    (found : Buckets.Renew.Available c idx rs)
    (last : a.data.idx=(batch a idx [.publish ids rs,.erase l]).ret.data) :
    let first := one a idx (.publish ids rs)
    let lines := ids.length+Buckets.Stream.count rs
    ∃t k d g w,finish.Runs s t w
        (c.space h f+residentRoom j lines first.time+frame.keys.card+reserve j) ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧ Serving a t k d g B ∧
      t.extra machine.cursor=.nil ∧ Layer mutableBase j a.data.idx a.book.tag (Arena.project k) d.root ∧
      d.space k g≤c.space h f+7*lines ∧
      w+d.potential g a.data.idx≤c.potential f idx+
        allowance navTime c idx ids a.book.tag rs+unitCost*first.time+charge j+248 := by
  obtain ⟨t,k,d,g,w,run,out,apart,ready,_,rest⟩ :=
    old.publish_erase_with factor eq apart root big history found last
  exact ⟨t,k,d,g,w,run,out,apart,ready,rest⟩

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
