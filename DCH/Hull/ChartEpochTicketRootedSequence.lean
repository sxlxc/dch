module

public import DCH.Hull.ChartEpochTicketRooted
public import DCH.Hull.ChartEpochTicketBurst
import Mathlib.Tactic

/-! The paid program preserves any primary representation proved invariant for the actual carry, from the first insertion through an arbitrary sequence of promotions. -/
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

def ClosedAdds (roots : State hs baseHeap j → Shape j) (big : 256≤j) :=
  ∀ (a : State hs baseHeap j) (p : Point) room fresh,
    Carries a p big room fresh (roots a) (roots (a.add p big room fresh).ret)

theorem preserve (rates : Rates) {big : 256≤j}
    (advance : ClosedAdds roots big) (ps : List Point)
    (ok : Legal big a (insertions ps)) (old : RootedChart hs j s frame (roots a) a cap fee) :
    ∃t w,∃ b : State hs baseHeap j,∃m q,Runs s t w (s.size+w) (insertions ps) ∧
      RootedChart hs j t frame (roots b) b m q ∧
      b.data.live=LowHistory.result a.data.live (insertions ps) ∧
      b.data.count=issued a.data.count (insertions ps) ∧
      w+rates.fullCredit b q≤rates.fullCredit a fee+budget rates hs j (insertions ps) := by
  induction ps generalizing s a cap fee with
  | nil => exact ⟨s,0,_,_,_,⟨rfl,rfl,le_rfl⟩,old,rfl,rfl,by simp [budget,insertions]⟩
  | cons p ps ih =>
    change Legal big a ((false,p)::insertions ps) at ok
    cases ok with
    | add room fresh few tail =>
      obtain ⟨u,m,n,q,step,next,_,paid⟩ := (old.argument p).expand rates p big room fresh
        (next_argument s p) few (advance a p room fresh)
      obtain ⟨t,w,b,m',q',loop,done,live,count,cost⟩ := ih tail next
      have exact_ := a.add_ok p big room fresh base_mono
      rw [exact_.2.1] at live
      rw [exact_.1] at count
      have run := step.peak_by_time
      have limit : u.size≤s.size+n := run.output_size
      refine ⟨t,n+w,b,m',q',⟨u,n,w,rfl,run.mono le_rfl ?_,loop.enlarge ?_⟩,done,live,count,?_⟩
      · change s.size+n≤_
        omega
      · omega
      · change _≤_+(rates.insertBudget hs*(j+1)+budget rates hs j (insertions ps))
        omega

theorem marked_burst (hs : Merger.Spec ops rep φ C) (big : 256≤j) (old : Cold s j)
    {roots : State hs baseHeap j → Shape j} (advance : ClosedAdds roots big)
    (init : ∀d db m H,roots (startState hs j) d db m H)
    (ps : List Point) (distinct : ps.Nodup) (few : ps.length<2*rankBudget j) :
    ∃t w,∃ b : State hs baseHeap j,∃m q,Runs s t w (s.size+w) (insertions ps) ∧
      RootedChart hs j t s.heap (roots b) b m q ∧ b.data.live=ps.toFinset ∧ b.data.count=ps.length ∧
      w+measured.fullCredit b q≤measured.credit (startState hs j) 0+
        budget measured hs j (insertions ps) := by
  have cap : ps.length≤2^(j+1) := by
    have small : rankBudget j≤j := (epoch_parameters big).2.2.2.1
    have power : j<2^j := Nat.lt_two_pow_self
    rw [pow_succ];omega
  have legal := admissible (startState hs j) big ps distinct (fun _ _ => Finset.notMem_empty _)
    (by change 0+_≤_;omega) (by change 0+_<_;omega)
  obtain ⟨t,w,b,m,q,run,next,live,count,paid⟩ :=
    preserve measured advance ps legal (frame:=s.heap) (.initial old rfl init)
  have first : measured.fullCredit (startState hs j) 0=measured.credit (startState hs j) 0 := by
    rw [Rates.fullCredit,extraCredit.zero (startState hs j) _ big rfl rfl,Nat.add_zero]
  rw [first] at paid
  change b.data.live=LowHistory.result ∅ (insertions ps) at live
  change b.data.count=issued 0 (insertions ps) at count
  rw [(added ps _ 0).1,Finset.union_empty] at live
  rw [(added ps ∅ _).2,Nat.zero_add] at count
  exact ⟨t,w,b,m,q,run,next,live,count,paid⟩

end Mixed
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
