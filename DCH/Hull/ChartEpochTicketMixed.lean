module

public import DCH.Hull.ChartEpochTicketPrune
public import DCH.Hull.ChartEpochTicketLowHistory
import Mathlib.Tactic

/-! Compose the physical routines through carries without a prescribed rank bound. Membership and all side conditions refer only to the functional history. -/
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

open LowHistory (Request Runs result issued)

variable {xs : List Request} {r₀ : Rates}


namespace Mixed

inductive Legal (big : 256≤j) : State hs baseHeap j → List Request → Prop where
  | nil (a : State hs baseHeap j) : Legal big a []
  | add {a : State hs baseHeap j} {p : Point} {xs : List Request}
      (room : a.data.count+1≤2^(j+1)) (fresh : p∉a.data.live)
      (few : a.data.live.card+1<2*rankBudget j)
      (rest : Legal big (a.add p big room fresh).ret xs) :
      Legal big a ((false,p)::xs)
  | erase {a : State hs baseHeap j} {p : Point} {xs : List Request}
      (live : p∈a.data.live) (easy : SimpleErase a p live)
      (rest : Legal big (a.erase p big live).ret xs) :
      Legal big a ((true,p)::xs)

def budget (rates : Rates) (hs : Merger.Spec ops rep φ C) (j : ℕ) (xs : List Request) :=
  (xs.map fun op => if op.1 then rates.pruneBudget hs j else rates.insertBudget hs*(j+1)).sum

theorem execute (rates : Rates) {big : 256≤j} (ok : Legal big a xs)
    (old : Low hs j s frame a cap fee) :
    ∃t w,∃ b : State hs baseHeap j,∃m q,Runs s t w (s.size+w) xs ∧ Low hs j t frame b m q ∧
      b.data.live=LowHistory.result a.data.live xs ∧ b.data.count=issued a.data.count xs ∧
      w+rates.fullCredit b q≤rates.fullCredit a fee+budget rates hs j xs := by
  induction ok generalizing s cap fee with
  | nil => exact ⟨s,0,_,_,_,⟨rfl,rfl,le_rfl⟩,old,rfl,rfl,by simp [budget]⟩
  | @add a p xs room fresh few rest ih =>
    obtain ⟨u,m,n,q,_,step,next,paid⟩ :=
      (old.argument p).expand rates p big room fresh (next_argument s p) few
    obtain ⟨t,w,b,m',q',loop,done,live,count,cost⟩ := ih next
    have exact_ := a.add_ok p big room fresh base_mono
    rw [exact_.2.1] at live
    rw [exact_.1] at count
    have run := step.peak_by_time
    have limit : u.size≤s.size+n := run.output_size
    refine ⟨t,n+w,b,m',q',⟨u,n,w,rfl,run.mono le_rfl ?_,loop.enlarge ?_⟩,done,live,count,?_⟩
    · change s.size+n≤_
      omega
    · omega
    · change _≤_+(rates.insertBudget hs*(j+1)+budget rates hs j xs)
      omega
  | @erase a p xs mem easy rest ih =>
    obtain ⟨u,m,n,q,step,next,_,paid⟩ :=
      (old.argument p).prune_paid rates p big mem (next_argument s p) easy
    obtain ⟨t,w,b,m',q',loop,done,live,count,cost⟩ := ih next
    have exact_ := a.erase_ok p big mem base_mono
    rw [exact_.2.1] at live
    rw [exact_.1] at count
    have run := step.peak_by_time
    have limit : u.size≤s.size+n := run.output_size
    refine ⟨t,n+w,b,m',q',⟨u,n,w,rfl,run.mono le_rfl ?_,loop.enlarge ?_⟩,done,live,count,?_⟩
    · change s.size+n≤_
      omega
    · omega
    · change _≤_+(rates.pruneBudget hs j+budget rates hs j xs)
      omega

theorem from_empty (hs : Merger.Spec ops rep φ C) (big : 256≤j) (old : Cold s j)
    (ok : Legal big (startState hs j) xs) :
    ∃t w,∃ b : State hs baseHeap j,∃m q,Runs s t w (s.size+w) xs ∧ Low hs j t s.heap b m q ∧
      b.data.live=LowHistory.result ∅ xs ∧ b.data.count=issued 0 xs ∧
      w+measured.fullCredit b q≤measured.credit (startState hs j) 0+budget measured hs j xs := by
  have pay := execute measured ok (.initial old (frame:=s.heap) rfl)
  have first : measured.fullCredit (startState hs j) 0=measured.credit (startState hs j) 0 := by
    rw [Rates.fullCredit,extraCredit.zero (startState hs j) _ big rfl rfl,Nat.add_zero]
  rw [first] at pay
  exact pay

end Mixed
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
