module

public import DCH.Hull.ChartEpochTicketPeelSpace
import Mathlib.Tactic

/-! Price the retained rows of one promotion and its whole sequence of visible deletions by the epoch capacity. -/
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


open JoinDelete (inputsAt)
open Epoch.Group
variable {S T : Finset Point} {right : Bool} {live : p∈a.data.live}
  {scope : Option (Finset ℕ)}


open Slot.Primary.Grove (packet)
open Slot.Primary.Grove.Upward (reports prepaid)
open JoinDelete.ReplyPath (remaining)

open LowHistory (Request Runs result issued)
open Parametric.Outer Kinetic.Tournament
namespace Mixed

/-- A numerical bound on epoch work. The coefficient is independent of the epoch. -/
def Capped (f : ℕ → ℕ) (k : ℕ) := ∃c,∀j : ℕ,256≤j → f j≤c*j^k

namespace Capped

variable {F G : ℕ → ℕ} {k l : ℕ}

theorem const (x : ℕ) : Capped (fun _ => x) 0 := ⟨x,by simp⟩

theorem linear : Capped id 1 := ⟨1,by simp⟩

theorem degree_le : Capped degree 1 := by
  refine ⟨1,fun j big => ?_⟩
  rw [one_mul,pow_one]
  exact (epoch_scales big).2.2.2.2

theorem widen (f : Capped F k) (le : k≤l) : Capped F l := by
  obtain ⟨c,h⟩ := f
  exact ⟨c,fun j big => (h j big).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) le))⟩

theorem add (f : Capped F k) (g : Capped G l) :
    Capped (fun j => F j+G j) (max k l) := by
  obtain ⟨c,h⟩ := f.widen (le_max_left k l)
  obtain ⟨d,i⟩ := g.widen (le_max_right k l)
  refine ⟨c+d,fun j big => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add (h j big) (i j big)

theorem mul (f : Capped F k) (g : Capped G l) :
    Capped (fun j => F j*G j) (k+l) := by
  obtain ⟨c,h⟩ := f
  obtain ⟨d,i⟩ := g
  refine ⟨c*d,fun j big => (Nat.mul_le_mul (h j big) (i j big)).trans_eq ?_⟩
  rw [pow_add,mul_mul_mul_comm]

theorem pow (f : Capped F k) (n : ℕ) : Capped (fun j => F j^n) (k*n) := by
  obtain ⟨c,h⟩ := f
  refine ⟨c^n,fun j big => (Nat.pow_le_pow_left (h j big) n).trans_eq ?_⟩
  rw [mul_pow,pow_mul]

theorem logarithm : Capped logBudget 1 := by
  refine ⟨2,fun j big => ?_⟩
  have le := Nat.clog_le_of_le_pow (show j+1≤2^j from Nat.lt_two_pow_self)
  rw [logBudget,pow_one]
  omega

theorem quartic_log : Capped (fun j => logBudget (j^4)) 1 := by
  obtain ⟨c,h⟩ := (const 2).add ((const 4).mul logarithm)
  exact ⟨c,fun j big => (Parametric.logBudget_power j 4).trans (h j big)⟩

theorem thirty_two {j : ℕ} (big : 256≤j) : j^32≤2^j := by
  induction j,big using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ (2:ℕ) j,mul_comm _ 2]
    refine le_trans ?_ (Nat.mul_le_mul_left 2 ih)
    have ratio := Nat.pow_le_pow_left (show 256*(j+1)≤257*j by omega) 32
    rw [mul_pow,mul_pow] at ratio
    apply Nat.le_of_mul_le_mul_left _ (show 0<256^32 by decide)
    rw [←Nat.mul_assoc _ 2 _]
    exact ratio.trans (Nat.mul_le_mul_right _ (by decide))

theorem capacity (f : Capped F k) (hk : k≤32) : ∃c,∀j : ℕ,256≤j → F j≤c*2^j := by
  obtain ⟨c,h⟩ := f.widen hk
  exact ⟨c,fun j big => (h j big).trans (Nat.mul_le_mul_left _ (thirty_two big))⟩

end Capped

namespace Capped

open Incremental.ResidentBase (deleteRate editCost)

theorem retirement : Capped (fun j => retirePrice j) 1 := by
  simp only [retirePrice,Buckets.Stream.cost,zero_mul,one_mul,zero_add,add_zero]
  exact ((((const _).mul logarithm).add (const 6)).add (const _)).add (const 72)

theorem reserve : Capped (fun j => charge j) 5 := by
  simp only [charge,SecondaryHeader.epochPrice,editCost,ite_true]
  have quartic_ := linear.pow 4
  exact (((const deleteRate).mul ((const 1).add quartic_)).mul quartic_log).add
    (((const 3).mul quartic_).add (const 20))

theorem removal : Capped removePrice 5 := by
  have enter := (const Epoch.Registry.rate).mul (linear.add (const 1))
  exact (((enter.add ((const 8).mul linear)).add retirement).add reserve).add (const 406)

theorem erase (rates : Rates) (hs : Merger.Spec ops rep φ C) :
    Capped (eraseAllowance rates hs) 10 := by
  have bank := ((linear.pow 4).mul quartic_log).pow 2
  have cost := removal.add ((const rates.scale).mul ((const (Tagged.factor hs baseHeap.toVerticalHeap)).mul
    ((linear.add (const 1)).add bank)))
  have prune := cost.add ((const (extraRate rates.comparison)).mul bank)
  have prim := (((const Epoch.Registry.rate).mul (linear.add (const 1))).add
    ((const 504).mul linear)).add (const 3240)
  have front := (((prune.add prim).add ((const 5212).mul linear)).add (const 249))
  exact front.add ((const 58744).mul (degree_le.mul (degree_le.add (const 1))))

theorem history (rates : Rates) (hs : Merger.Spec ops rep φ C) :
    Capped (fun j => initialRate rates hs*(4*j^4)+combined rates hs j (degree j)) 11 := by
  have begin_ := (const (initialRate rates hs)).mul ((const 4).mul (linear.pow 4))
  have ins := (const (rates.insertBudget hs)).mul (degree_le.mul (linear.add (const 1)))
  exact begin_.add (ins.add ((erase rates hs).mul degree_le))

end Capped

/-- This common peak includes the caller's frame and all rows allocated by the
insertion, removal and publication programs, including rows no longer in use. -/
theorem promoted_space (hs : Merger.Spec ops rep φ C) :
    ∃rate,∀{j : ℕ},256≤j → degree j<2*rankBudget j →
      ∀{s : Work 105},Cold s j → ∀ps : List Point,ps.Nodup → ps.length=degree j →
        ∀ds,VisibleOrder ps.toFinset ds → Replay hs j s ps ds (rate*2^j+s.heap.keys.card) := by
  obtain ⟨rate,limit⟩ := (Capped.history measured hs).capacity (by decide)
  refine ⟨rate,?_⟩
  intro j big few s old ps distinct len ds seen
  obtain ⟨t,w,u,v,b,m,q,run,tail,ready,result,count,total⟩ :=
    burst_peel hs big few old ps distinct len ds seen
  have le := seen.length
  rw [List.toFinset_card_of_nodup distinct,len] at le
  have room : initialRate measured hs*(4*j^4)+combined measured hs j ds.length+s.heap.keys.card≤
      rate*2^j+s.heap.keys.card :=
    Nat.add_le_add_right ((Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _) _).trans
      (limit j big)) _
  exact ⟨t,w,u,v,b,m,q,run.enlarge room,tail.enlarge room,ready,result,count,total⟩

theorem promoted_sequence_32 (hs : Merger.Spec ops rep φ C) (old : Cold s 256)
    (ps : List Point) (distinct : ps.Nodup) (len : ps.length=32)
    (ds : List Point) (seen : VisibleOrder ps.toFinset ds) :
    Replay hs 256 s ps ds (initialRate measured hs*(4*256^4)+combined measured hs 256 ds.length+
      s.heap.keys.card) :=
  burst_peel hs le_rfl (by decide) old ps distinct (len.trans (by decide)) ds seen

end Mixed

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
