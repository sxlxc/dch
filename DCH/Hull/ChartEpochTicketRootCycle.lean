module

public import DCH.Hull.ChartEpochTicketRootIsolate
public import DCH.Hull.ChartEpochTicketSoloCredit
import Mathlib.Tactic

/-! Finish the journal of a visible deletion in a multi-level block with other occupied ranks. Retain the report and path terms on the left of the bound. -/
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

/-- The same primary, publication and erasure sequence at every positive height. -/
def eraseTree := eraseWith repairArm

theorem tree_payment {w fee after x y pre post time front scale coeff rate
    other budget extra j extraBefore extraAfter price r debt reserve₀ amount l m base : ℕ}
    (paid : w+after≤fee+extra+coeff*front+charge j+248)
    (ascent : price+22*r+debt+reserve₀≤amount+298)
    (left : l≤2*j) (right : m≤2*j) (clock : front≤time)
    (step : time+post≤pre+rate) (large : coeff≤scale)
    (funds : extra+charge j+extraAfter≤extraBefore+budget)
    (source : x=fee+scale*pre+extraBefore) (target : y=after+scale*post+extraAfter) :
    (base+48)*(j+1)+8*j+35*l+189*m+255+price+22*r+1+w+y+debt+reserve₀≤
      x+(other+scale*rate+budget+(base*(j+1)+504*j+3240)+5212*j+249)+amount := by
  have factor := Nat.mul_le_mul large clock
  have mul := Nat.mul_le_mul_left scale step
  rw [Nat.mul_add,Nat.mul_add] at mul
  rw [Nat.add_mul]
  omega

set_option maxRecDepth 4096 in
theorem Marked.erase_tree (rates : Rates) (start : Marked a s h c f A (Mixed.forest a))
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame)
    (big : 256≤j) (arg : Argument s p) (seen : Visible a p live)
    (many : Deep a p live) (small : Owner.Solo.Short a p live)
    (few : (Owner.Solo.changed a p big live).length<2*rankBudget j)
    (paired : PairedRoot a.data.idx) :
    let S := Owner.removedLines a p live
    let r := (Slot.Primary.Grove.packet S p).length
    let b := (a.erase p big live).ret
    let ids := (Owner.Solo.prior a p live).map a.book.tag
    let rs := Writer.reports (rankBudget j) (Owner.Solo.changed a p big live)
    let clock := (one b a.data.idx (.publish ids rs)).time
    let lines := ids.length+Buckets.Stream.count rs
    ∃t m w q ys,
      let price := rootRoom p ys (Owner.Solo.prior a p live).length r (Owner.Solo.changed a p big live).length
      eraseTree.Runs s t w (c.space h f+price+residentRoom j lines clock+frame.keys.card+reserve j) ∧
      Low hs j t frame b m q ∧ RootedChart hs j t frame (Mixed.forest b) b m q ∧
      m≤c.space h f+price+7*lines ∧
      2^ys.length≤a.data.count ∧ (∀U∈ys,p∈UpperChain U ∧ U⊆S) ∧
      w+rates.fullCredit b q+7000*remaining p ys+13922*r ≤
        rates.fullCredit a (c.potential f a.data.idx)+rates.eraseBudget hs j+prepaid S ys := by
  let b := (a.erase p big live).ret
  let ids := (Owner.Solo.prior a p live).map a.book.tag
  let rs := Writer.reports (rankBudget j) (Owner.Solo.changed a p big live)
  obtain ⟨r,after,ys,price,B,fb,go,heap,sep,root,isolated,growth,depth,sub,bill⟩ :=
    start.begin_root eq dis big arg seen many small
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
  have full := Routine.seq_runs (port 0) go run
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
  have bound := tree_payment (base:=Epoch.Registry.rate) (other:=removePrice j) paid
    (bill.trans (Nat.add_le_add_left (by decide : 296≤298) _)) left
    (few.le.trans (Nat.mul_le_mul_left 2 lim)) clock step large funds (source a _) (source _ _)
  rw [rates.compare_eq] at bound
  refine ⟨t,_,_,_,ys,full.mono le_rfl ?_,.live out apart ready pair,
    .live out apart ⟨active,ready.root,ready.index⟩ pair,
    room.trans (Nat.add_le_add_right growth _),depth,sub,bound⟩
  clear * - size growth
  omega

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
