module

public import DCH.Hull.ChartEpochTicketCleanPass
public import DCH.Hull.ChartEpochTicketLogPass
public import DCH.Hull.ChartEpochTicketCleanCycle
import Mathlib.Tactic

/-! Positive erasure with the exact removal log retained through the secondary publication and deletion. -/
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

open Slot.Primary.Grove (Archived tombstones)
open Slot.Primary.Grove.Cleanup (time space Bill)
variable {past : Archived rep j}

def loggedPositive := Routine.seq 0 bank.loggedQueue (finish.bank 1)

set_option maxRecDepth 4096 in
theorem Stamped.erase_logged (rates : Rates) (start : Stamped a s h c f A past)
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame)
    (big : 256≤j) (arg : Argument s p) (seen : Visible a p live)
    (high : ¬Owner.rankZero a p live) (small : Owner.Solo.Short a p live)
    (few : (Owner.Solo.changed a p big live).length<2*rankBudget j)
    (paired : PairedRoot a.data.idx) :
    let target := Slot.target a p live
    let report := Owner.revealed a p live
    let b := (a.erase p big live).ret
    let ids := (Owner.Solo.prior a p live).map a.book.tag
    let rs := Writer.reports (rankBudget j) (Owner.Solo.changed a p big live)
    let clock := (one b a.data.idx (.publish ids rs)).time
    let lines := ids.length+Buckets.Stream.count rs
    ∃t k d g w B block head bs head_,
      let price := cleanupRoom report head bs (Owner.Solo.prior a p live).length (Owner.Solo.changed a p big live).length+bs.length
      loggedPositive.Runs (recordState s .nil) (recordState t head_) w (c.space h f+price+residentRoom j lines clock+frame.keys.card+reserve j) ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧
      Stamped b t k d g B (Function.update past target block) ∧ PairedRoot b.data.idx ∧
      d.space k g≤c.space h f+price+7*lines ∧
      Settlement a past p live block head bs ∧ Taken past a p live block bs ∧
      Slot.Primary.Grove.Cleanup.Log t.heap head_ (bs.map Bill.point).reverse ∧
      w+rates.fullCredit b (d.potential g b.data.idx)+((head::bs).map owed).sum+
        (13834*report.length+13910*bs.length) ≤
        rates.fullCredit a (c.potential f a.data.idx)+rates.eraseBudget hs j+((head::bs).map Bill.credit).sum := by
  let b := (a.erase p big live).ret
  let ids := (Owner.Solo.prior a p live).map a.book.tag
  let rs := Writer.reports (rankBudget j) (Owner.Solo.changed a p big live)
  obtain ⟨r,after,head,bs,block,B,fb,head_,go,heap,sep,root,isolated,growth,tally,taken,bill⟩ :=
    start.begin_logged eq dis big arg seen high small
  have journal := Owner.Solo.short_journal a p big live seen small
  have history := Receipts.erase a p big live
  rw [journal] at isolated history
  have last : b.data.idx=(batch b a.data.idx [.publish ids rs,.erase (a.book.tag p)]).ret.data := by
    have correct := (erase_exact a p big live).index
    unfold Journal.publish at correct
    rw [journal] at correct
    exact correct
  have found := paired.short c _ _ (Nat.add_pos_left (by decide) _) few
  have pair := start.serving.paired_publish big seen small paired found
  obtain ⟨t,k,d,g,w,run,out,apart,ready,active,_,_,room,paid⟩ :=
    isolated.publish_erase_with rates.renew_eq heap sep root big history found last
  have full := Routine.seq_runs 0 go (finish.bank_runs (fun _ : Fin 1 => head_) run)
  obtain ⟨housed,log_⟩ := active.read_log out
  have size := start.serving.room eq
  obtain ⟨clock,funds⟩ := start.serving.expense_publish big seen small navTime
  have step := (a.erase_ok p big live base_mono).2.2
  have large : rates.later≤rates.scale := by unfold Rates.scale insertionScale;omega
  have source : ∀(a : State hs baseHeap j) (x : ℕ),
      rates.fullCredit a x=x+rates.scale*a.data.balance+extraCredit a navTime := by
    intro a x
    rw [rates.compare_eq];rfl
  have lim : rankBudget j≤j := (epoch_parameters big).2.2.2.1
  have left : (Owner.Solo.prior a p live).length≤2*j :=
    Nat.le_trans (Nat.le_of_lt small) (Nat.mul_le_mul_left 2 lim)
  rw [Nat.add_assoc _ (13834*_) (13944*_)] at bill
  have bound := tree_payment (base:=Epoch.Registry.rate) (other:=removePrice j) paid bill left
    (few.le.trans (Nat.mul_le_mul_left 2 lim)) clock step large funds (source a _) (source _ _)
  rw [rates.compare_eq] at bound
  refine ⟨t,k,d,g,_,B,block,head,bs,head_,full.mono le_rfl ?_,out,apart,
    ⟨housed,ready.root,ready.index⟩,pair,room.trans (Nat.add_le_add_right (by rw [←Nat.add_assoc (c.space h f)];exact growth) _),tally,taken,log_,?_⟩
  · clear * - size growth
    omega
  clear * - bound
  apply Nat.le_trans _ bound
  omega

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
