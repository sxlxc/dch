module

public import DCH.Hull.ChartEpochTicketLowEdit
import Mathlib.Tactic

/-! Execute any legal mixed trace strictly before the first rank carry. Even if the live set returns to empty, every later call continues on the actual saved heap. -/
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

namespace LowHistory
abbrev Request := Bool × Point

def valid (j : ℕ) (S : Finset Point) (count : ℕ) : List Request → Prop
  | [] => True
  | (del,p)::xs =>
    (editOp del p).legal S ∧ editsCount del count<degree j ∧
    valid j ((editOp del p).apply S) (editsCount del count) xs

def result (S : Finset Point) : List Request → Finset Point
  | [] => S
  | (del,p)::xs => result ((editOp del p).apply S) xs

def issued (count : ℕ) : List Request → ℕ
  | [] => count
  | (del,_)::xs => issued (editsCount del count) xs

def allowance (r : Rates) (hs : Merger.Spec ops rep φ C) (j : ℕ) (xs : List Request) :=
  (xs.map fun op => r.budget hs j op.1).sum

/- The entire trace uses one peak bound. The store on the output of one
routine is the input to the next with just the two argument ports set. -/
def Runs (s t : Work 105) (w peak : ℕ) : List Request → Prop
  | [] => s=t ∧ w=0 ∧ s.size≤peak
  | (del,p)::xs => ∃u n m,w=n+m ∧
    (edit del).Runs (nextRequest s p) u n peak ∧ Runs u t m peak xs

variable {S : Finset Point} {count credit w peak : ℕ} {xs : List Request} {r₀ : Rates}

theorem Runs.enlarge (old : Runs s t w peak xs) (more : peak≤cap) :
    Runs s t w cap xs := by
  induction xs generalizing s w with
  | nil => exact ⟨old.1,old.2.1,old.2.2.trans more⟩
  | cons x xs ih =>
    obtain ⟨d,p⟩ := x
    obtain ⟨u,n,m,eq,step,tail⟩ := old
    exact ⟨u,n,m,eq,step.mono le_rfl more,ih tail⟩

theorem execute (big : 256≤j) (old : represented r₀ hs j s frame S count credit)
    (ok : valid j S count xs) :
    ∃t w q,Runs s t w (s.size+w) xs ∧
      represented r₀ hs j t frame (result S xs) (issued count xs) q ∧
      w+q≤credit+allowance r₀ hs j xs := by
  induction xs generalizing S s count credit with
  | nil => exact ⟨s,0,credit,⟨rfl,rfl,le_rfl⟩,old,by simp [allowance]⟩
  | cons x xs ih =>
    obtain ⟨del,p⟩ := x
    obtain ⟨legal,small,tail⟩ := ok
    obtain ⟨u,n,v,call,mid,paid⟩ := (old.argument p).update del p legal (next_argument s p) big small
    obtain ⟨t,m,q,loop,done,cost⟩ := ih mid tail
    have limit : u.size≤s.size+n := call.output_size
    refine ⟨t,n+m,q,⟨u,n,m,rfl,call.mono le_rfl ?_,loop.enlarge ?_⟩,done,?_⟩
    · change s.size+n≤_
      omega
    · omega
    · change _≤credit+(r₀.budget hs j del+allowance r₀ hs j xs)
      omega

theorem from_empty (hs : Merger.Spec ops rep φ C) (big : 256≤j) (old : Cold s j)
    (ok : valid j ∅ 0 xs) :
    ∃t w q,Runs s t w (s.size+w) xs ∧
      represented measured hs j t s.heap (result ∅ xs) (issued 0 xs) q ∧
      w+q≤measured.credit (startState hs j) 0+allowance measured hs j xs :=
  execute big (old.represented measured hs) ok

end LowHistory
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
