module

public import DCH.Hull.ChartEpochTicketGrove
public import DCH.Parametric.CompactCredit
import Mathlib.Tactic

/-! The short insertion histories use space linear in the fixed epoch capacity, including the caller frame, temporary queues, and all retained rows. -/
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


open Parametric.Outer
open Kinetic.Tournament

variable {roots : State hs baseHeap j → Shape j}
namespace Mixed

def initialRate (rates : Rates) (hs : Merger.Spec ops rep φ C) :=
  rates.scale * symbolicFee hs baseHeap.toVerticalHeap

private theorem work_math {u v x y fee extra start budget scale w : ℕ}
    (pay : w+(fee+scale*v+extra)≤0+scale*u+budget)
    (small : u≤start) (preserved : start≤v+x*y) :
    w≤scale*x*y+budget := by
  have le := Nat.mul_le_mul_left scale (small.trans preserved)
  rw [Nat.mul_add,←Nat.mul_assoc] at le
  omega

theorem actual_work (rates : Rates) (hs : Merger.Spec ops rep φ C) (a : State hs baseHeap j)
    {w budget fee : ℕ} (big : 256≤j)
    (paid : w+rates.fullCredit a fee≤rates.credit (startState hs j) 0+budget) :
    w ≤ initialRate rates hs*(4*j^4)+budget :=
  work_math paid ((startState hs j).data.empty_bank rfl) (a.data.preserved big base_mono)

theorem quartic (big : 256≤j) : j^4≤2^j := by
  have h : 16≤j := by omega
  clear big
  induction j, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ (2:ℕ) n]
    refine le_trans ?_ (Nat.mul_le_mul_right 2 ih)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    ring_nf
    omega

theorem price_list (rates : Rates) (hs : Merger.Spec ops rep φ C) (j : ℕ) (ps : List Point) :
    budget rates hs j (insertions ps)=rates.insertBudget hs*(ps.length*(j+1)) := by
  induction ps with
  | nil => simp [budget,insertions]
  | cons p ps ih =>
    change rates.insertBudget hs*(j+1)+budget rates hs j (insertions ps)=_
    rw [ih,List.length_cons]
    ring

private theorem allowance_math {n j x y : ℕ} (big : 256≤j) (small : n≤2*j) :
    x*(4*j^4)+y*(n*(j+1))≤(4*x+4*y)*2^j := by
  have q := quartic big
  have bound : n*(j+1)≤4*2^j := by
    have h := Nat.mul_le_mul small (show j+1≤2*j by omega)
    have h' := Nat.pow_le_pow_right (show 0<j by omega) (show 2≤4 by decide)
    nlinarith only [q,h,h']
  have a := Nat.mul_le_mul_left x (Nat.mul_le_mul_left 4 q)
  have b := Nat.mul_le_mul_left y bound
  exact (Nat.add_le_add a b).trans_eq (by ring)

def spaceRate (rates : Rates) (hs : Merger.Spec ops rep φ C) :=
  4*initialRate rates hs+4*rates.insertBudget hs

theorem forest_space (hs : Merger.Spec ops rep φ C) (big : 256≤j) (old : Cold s j)
    (ps : List Point) (distinct : ps.Nodup) (few : ps.length<2*rankBudget j) :
    ∃t w,∃ b : State hs baseHeap j,∃m q,
      Runs s t w (spaceRate measured hs*2^j+s.heap.keys.card) (insertions ps) ∧
      RootedChart hs j t s.heap (forest b) b m q ∧ b.data.live=ps.toFinset ∧ b.data.count=ps.length ∧
      w+measured.fullCredit b q≤measured.credit (startState hs j) 0+
        measured.insertBudget hs*(ps.length*(j+1)) := by
  obtain ⟨t,w,b,m,q,run,next,live,count,paid⟩ := forest_burst hs big old ps distinct few
  rw [price_list] at paid
  have limit := few.le.trans (Nat.mul_le_mul_left 2 (epoch_parameters big).2.2.2.1)
  have bound := (actual_work measured hs b big paid).trans (allowance_math big limit)
  refine ⟨t,w,b,m,q,run.enlarge ?_,next,live,count,paid⟩
  rw [Nat.add_comm s.size]
  exact Nat.add_le_add_right bound _

end Mixed
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
