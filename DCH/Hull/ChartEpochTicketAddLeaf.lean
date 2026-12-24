module

public import DCH.Hull.ChartEpochTicketHitPrice
import Mathlib.Tactic

/-! A complete insertion into a nonempty directory with two sentinel keys. The emitted journal, successful comparisons and zero transfer count follow from the starting representation and the rank capacity. -/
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

def nextAdd := Routine.seq (port 0) (handoff wires.add bank.insert) finish

def addSpace (j front clock : ℕ) := 334*front+38+residentRoom j 1 clock

def addPrice (unitCost j front clock : ℕ) :=
  (Epoch.Registry.rate+2169)*(j+1)+80075*front+1591+1+
    Buckets.Stream.cost navTime j 1 1 0+(unitCost+21)*clock+8

private theorem add_paid {w start before after rate clock fee : ℕ}
    (paid : w+after≤before+fee+rate*clock+8) :
    start+1+w+after≤before+(start+1+fee+rate*clock+8) := by omega

set_option maxRecDepth 4096 in
theorem Serving.add_leaf {unitCost : ℕ} (factor : JournalAdapter.multiplier keyTime navTime=unitCost)
    (old : Serving a s h c f A)
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame) (p : Point)
    (big : 256≤j) (room : a.data.count+1≤2^(j+1)) (fresh : p∉a.data.live)
    (arg : Argument s p) (slot : HasSlot a) (paired : PairedRoot a.data.idx) :
    let b := (a.add p big room fresh).ret
    let front := (emitAdd a p big room fresh).primary
    let clock := (batch b a.data.idx [.publish [] [singletonReport p]]).time
    ∃t k d g n B,nextAdd.Runs s t n (c.space h f+addSpace j front clock+frame.keys.card) ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧ Serving b t k d g B ∧
      t.extra machine.cursor=.nil ∧ Layer mutableBase j b.data.idx b.book.tag (Arena.project k) d.root ∧
      PairedRoot b.data.idx ∧ d.space k g≤c.space h f+334*front+45 ∧
      n+d.potential g b.data.idx≤c.potential f a.data.idx+addPrice unitCost j front clock := by
  let b := (a.add p big room fresh).ret
  obtain ⟨r,after,d,go,heap,sep,entry,cmds,index,growth,potential⟩ :=
    old.begin_add eq dis p big room fresh arg
  have journal := single_journal a p big room fresh slot
  rw [journal] at entry cmds
  obtain ⟨B,fb,isolated⟩ := isolate cmds index
  have final : b.data.idx=(batch b a.data.idx [.publish [] [singletonReport p]]).ret.data := by
    have id := (add_exact a p big room fresh).index
    unfold Journal.publish at id
    rw [journal] at id
    exact id
  have ready := single_resident a p big room fresh paired journal entry
  obtain ⟨t,k,post,g,n,run,out,apart,active,stop,layer_,space,paid⟩ :=
    isolated.complete factor heap sep entry.root big ready final
  have postRoot := paired.after (p:=p) entry final
  have full := Routine.seq_runs (port 0) go run
  have size := old.room eq
  rw [potential] at paid
  refine ⟨t,k,post,g,_,B,full.mono le_rfl ?_,out,apart,active,stop,layer_,postRoot,?_,?_⟩
  · unfold addSpace
    omega
  · omega
  · unfold addPrice
    exact add_paid paid

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
