module

public import DCH.Hull.ChartEpochTicketSoloBudget
import Mathlib.Tactic

/-! Charge the guarded deletion, including its secondary commands, to one potential on the same live and archived rows. -/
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


def Rates.eraseBudget (rates : Rates) (hs : Merger.Spec ops rep φ C) (j : ℕ) :=
  rates.pruneBudget hs j + primaryTime j + 5212*j + 249

private theorem solo_payment {w fee after old next x y pre post time front scale coeff rate
    other budget extra j extraBefore extraAfter : ℕ}
    (paid : w+next+after≤old+fee+soloTime j extra coeff front)
    (covered : old≤5212*j) (clock : front≤time)
    (step : time+post≤pre+rate) (large : coeff≤scale)
    (funds : extra+charge j+extraAfter≤extraBefore+budget)
    (source : x=fee+scale*pre+extraBefore) (target : y=after+scale*post+extraAfter) :
    w+y≤x+(other+scale*rate+budget+primaryTime j+5212*j+249) := by
  have factor := Nat.mul_le_mul large clock
  have mul := Nat.mul_le_mul_left scale step
  rw [Nat.mul_add,Nat.mul_add] at mul
  unfold soloTime at paid
  omega

set_option maxRecDepth 4096 in
theorem Selected.erase_paid (rates : Rates) (start : Selected a s h c f A p live S T right)
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame)
    (big : 256≤j) (arg : Argument s p) (seen : p∈UpperChain (S∪T))
    (two : 1<(S∪T).card) (few : (S∪T).card<2*rankBudget j)
    (paired : PairedRoot a.data.idx) :
    let b := (a.erase p big live).ret
    let I := inputsAt false S T
    let price := primaryRoom j (I.report (I.replace right p [])).length
    let ids := (Owner.Solo.prior a p live).map a.book.tag
    let rs := Writer.reports (rankBudget j) (Owner.Solo.changed a p big live)
    let clock := (one b a.data.idx (.publish ids rs)).time
    let lines := ids.length+Buckets.Stream.count rs
    ∃t m w q,Terminal.erase.Runs s t w
        (c.space h f+price+residentRoom j lines clock+frame.keys.card+reserve j) ∧
      Low hs j t frame b m q ∧ m≤c.space h f+price+7*lines ∧
      w+rates.fullCredit b q≤rates.fullCredit a (c.potential f a.data.idx)+rates.eraseBudget hs j := by
  obtain ⟨visible,_,small,_⟩ := start.short big seen two few
  obtain ⟨t,k,d,g,w,B,run,heap,apart,service,pair,_,_,space,payment⟩ :=
    start.erase_short rates.renew_eq eq dis big arg seen two few paired
  obtain ⟨clock,funds⟩ := start.expense big visible small navTime
  have step := (a.erase_ok p big live base_mono).2.2
  have large : rates.later≤rates.scale := by unfold Rates.scale insertionScale;omega
  have source : ∀(a : State hs baseHeap j) (x : ℕ),
      rates.fullCredit a x=x+rates.scale*a.data.balance+extraCredit a navTime := by
    intro a x
    rw [rates.compare_eq];rfl
  have bound := solo_payment (other:=removePrice j) payment (solo_credit S T big few) clock step large
    funds (source a _) (source _ _)
  rw [rates.compare_eq] at bound
  exact ⟨t,_,w,_,run,.live heap apart service pair,space,bound⟩

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
