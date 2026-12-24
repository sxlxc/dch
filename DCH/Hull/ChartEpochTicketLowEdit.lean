module

public import DCH.Hull.ChartEpochTicketLowBank
public import DCH.Machine.PeakByTime
public import DCH.Hull.ChartStore
import Mathlib.Tactic

/-! The public set semantics for the two fixed routines before the first carry. A caller supplies a point and operation, never a journal or endpoint witness. -/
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

variable {r₀ : Rates} {count credit : ℕ} {S : Finset Point}

def represented (r : Rates) (hs : Merger.Spec ops rep φ C) (j : ℕ)
    (s : Work 105) (frame : Rows 6) (S : Finset Point) (count credit : ℕ) :=
  ∃(a : State hs baseHeap j) (cap fee : ℕ),Low hs j s frame a cap fee ∧ SingleRank a ∧
    a.data.live=S ∧ a.data.count=count ∧ r.credit a fee=credit

theorem Cold.represented (r : Rates) (hs : Merger.Spec ops rep φ C) (old : Cold s j) :
    Terminal.represented r hs j s s.heap ∅ 0 (r.credit (startState hs j) 0) :=
  ⟨_,0,0,.initial old rfl,single_start hs j,rfl,rfl,rfl⟩

theorem represented.argument (old : represented r₀ hs j s frame S count credit) (p : Point) :
    represented r₀ hs j (nextRequest s p) frame S count credit := by
  obtain ⟨a,cap,fee,before,rest⟩ := old
  exact ⟨a,cap,fee,before.argument p,rest⟩

theorem represented.view (old : represented r₀ hs j s frame S count credit) :
    ∃(a : State hs baseHeap j) (h : Rows 6),a.data.live=S ∧ a.data.count=count ∧
      s.heap=h ∪ frame ∧ h.Disjoint frame ∧
      Layer mutableBase j a.data.idx a.book.tag (Arena.project h) (s.extra (operand 105 1)) := by
  obtain ⟨a,_,_,before,_,live,number,_⟩ := old
  obtain ⟨h,ok⟩ := before.view
  exact ⟨a,h,live,number,ok⟩

def edit (del : Bool) := if del then erase else add
def editsCount (del : Bool) (n : ℕ) := if del then n else n+1

set_option maxRecDepth 4096 in
theorem represented.update (old : represented r₀ hs j s frame S count credit)
    (del : Bool) (p : Point) (legal : (editOp del p).legal S) (arg : Argument s p)
    (big : 256≤j) (small : editsCount del count<degree j) :
    ∃t w q,(edit del).Runs s t w (s.size+w) ∧
      represented r₀ hs j t frame ((editOp del p).apply S) (editsCount del count) q ∧
      w+q≤credit+r₀.budget hs j del := by
  obtain ⟨a,cap,fee,before,rank,rfl,rfl,rfl⟩ := old
  cases del with
  | false =>
    have fresh : p∉a.data.live := legal
    obtain ⟨room,t,m,w,q,run,next,post,_,paid⟩ :=
      before.insert_paid r₀ rank p big fresh arg small
    have correct := a.add_ok p big room fresh base_mono
    exact ⟨t,w,_,run.peak_by_time,⟨_,m,q,next,post,correct.2.1,correct.1,rfl⟩,paid⟩
  | true =>
    have live : p∈a.data.live := legal
    obtain ⟨t,m,w,q,run,next,post,_,paid⟩ := before.erase_paid r₀ rank p big live arg
    have correct := a.erase_ok p big live base_mono
    exact ⟨t,w,_,run.peak_by_time,⟨_,m,q,next,post,correct.2.1,correct.1,rfl⟩,paid⟩

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
