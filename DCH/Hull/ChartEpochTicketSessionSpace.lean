module

public import DCH.Hull.ChartEpochTicketSessionRun
import Mathlib.Tactic

/-! A fixed initial work bank handles interleaved calls. Peak space is independent of the number of queries. -/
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


open VerticalFold (SmallReply smallPort)
open IntervalTree.BTree.Addressed.DirectoryMachine (Ratio)
open Incremental.ResidentBase (Image)
variable {cap fee : ℕ} {roots : Shape j}


open LowHistory (Request)
open Parametric.Outer Kinetic.Tournament

namespace Mixed.Forest
namespace Session
variable {u v y : DeskState} {S : Finset Point} {w peak : ℕ}

theorem start (hs : Merger.Spec ops rep φ C) :
    ∃rate,∀{j : ℕ},256≤j → ∀{u : DeskState},Cold (inside u) j →
      ∀xs : List Action,Allowed j ∅ 0 (updates xs) → j^10*(updates xs).length≤2^j →
      ∃v w,∃ b : State hs baseHeap j,∃m q,
        Calls j (u.size+rate*2^j) ∅ u v w xs ∧
        RootedChart hs j (inside v) u.heap (forest b) b m q ∧
        b.data.live=LowHistory.result ∅ (updates xs) ∧ b.data.count=LowHistory.issued 0 (updates xs) ∧
        w+measured.fullCredit b q≤measured.credit (startState hs j) 0+bill measured hs j 0 (updates xs) := by
  obtain ⟨C,unit⟩ := price_capped measured hs
  refine ⟨initialRate measured hs*4+C+40*(36*baseHeap.factor+13),?_⟩
  intro j big u old xs ok small
  have clear : ∀d db m H,forest (startState hs j) d db m H := by
    intro d db m H r hr
    exact (List.not_mem_nil hr).elim
  obtain ⟨v,w,b,m,q,seq,ready,live,count,paid⟩ :=
    run measured big (u:=u) (.initial old (frame:=u.heap) rfl clear) ok
  have first : measured.fullCredit (startState hs j) 0=measured.credit (startState hs j) 0 := by
    rw [Rates.fullCredit,extraCredit.zero (startState hs j) _ big rfl rfl,Nat.add_zero]
  rw [first] at paid
  refine ⟨v,w,b,m,q,seq.enlarge ?_,ready,live,count,paid⟩
  have charge := bill_le measured hs big (Nat.zero_le _) ok
  have bound : bill measured hs j 0 (updates xs)≤C*2^j := by
    apply (charge.trans (Nat.mul_le_mul_right _ (unit j big))).trans
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ small
  have real_ := actual_work measured hs b big paid
  rw [Nat.add_mul,Nat.add_mul,Nat.add_assoc u.size]
  refine Nat.add_le_add_left (Nat.add_le_add (real_.trans ?_) ?_) _
  · rw [Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 (quartic big))) bound
  · rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le)

end Session
end Mixed.Forest

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
