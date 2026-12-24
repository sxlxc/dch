module

public import DCH.Hull.ChartEpochTicketPeel
public import DCH.Hull.ChartEpochTicketMarkedBottom
import Mathlib.Tactic

/-! Use the very same program on a leaf and on a promoted block, retaining all roots through publication. -/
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

private theorem add_credit {before after pre post x y w price rate clock add scale fee : ℕ}
    (base : w+after≤before+price) (tagged : clock+post≤pre+rate)
    (extra : fee+y≤x+add) :
    w+(after+scale*post+y)≤before+scale*pre+x+(price+scale*rate+add) := by
  have mul := Nat.mul_le_mul_left scale ((Nat.le_add_left post clock).trans tagged)
  rw [Nat.mul_add] at mul
  omega

set_option maxRecDepth 4096 in
theorem retire_at_leaf {keep fresh : BlockImage j → Prop} (rates : Rates) (big : 256≤j)
    (old : Serving a s h c f A) (stored : bank.Housed a ⟨s.extra,h⟩ c f A keep)
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame) (arg : Argument s p)
    (pair : PairedRoot a.data.idx) (bottom : Owner.rankZero a p live)
    (miss high : Code37) (rule : Retiring a p big live keep fresh) :
    let b := (a.erase p big live).ret
    ∃t k d g w,(Routine.seq (port 0) (handoff wires.erase (bank.branchCases miss high)) finish).Runs s t w (s.size+w) ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧ Serving b t k d g A ∧
      bank.Housed b ⟨t.extra,k⟩ d g A fresh ∧ PairedRoot b.data.idx ∧
      w+rates.fullCredit b (d.potential g b.data.idx)≤
        rates.fullCredit a (c.potential f a.data.idx)+rates.pruneBudget hs j := by
  let b := (a.erase p big live).ret
  let l := a.book.tag p
  obtain ⟨r,after,go,heap,sep,entry,index,_⟩ :=
    old.begin_retirement stored eq dis p big live arg miss high rule bottom
  have journal := Owner.bottom_journal a p big live bottom
  rw [journal] at entry
  have final : b.data.idx=(batch b a.data.idx [.publish [l] [],.erase l]).ret.data := by
    have id := (erase_exact a p big live).index
    unfold Journal.publish at id
    rw [journal] at id
    exact id
  have history := erase_entry (pre:=[]) (ids:=[l]) (rs:=[]) (tail:=[.erase l]) a p big live journal
  obtain ⟨t,k,g,e,n,run,out,apart,ready,housed,_,_,_,paid⟩ :=
    entry.retire_erase_with index heap sep big (entry.retirement_legal history) final
  have full := Routine.seq_runs (port 0) go run
  refine ⟨t,k,_,g,_,full.peak_by_time,out,apart,ready,housed,pair.remove p big live bottom,?_⟩
  exact add_credit (price:=removePrice j) (scale:=rates.scale) (by unfold removePrice;omega)
    (a.erase_ok p big live base_mono).2.2 (extraCredit.erase a rates.comparison p big live)

set_option maxRecDepth 4096 in
theorem erase_bottom (rates : Rates) (big : 256≤j) {cap fee : ℕ}
    (old : RootedChart hs j s frame (forest a) a cap fee)
    (arg : Argument s p) (bottom : Owner.rankZero a p live) :
    let b := (a.erase p big live).ret
    ∃t m w q,eraseTree.Runs s t w (s.size+w) ∧
      RootedChart hs j t frame (forest b) b m q ∧
      w+rates.fullCredit b q≤rates.fullCredit a fee+rates.pruneBudget hs j := by
  obtain ⟨h,c,f,A,eq,dis,mark,pair,feeEq⟩ := marked_full old live
  obtain ⟨t,k,d,g,w,run,out,apart,ready,housed,paired,cost⟩ :=
    retire_at_leaf rates big mark.serving mark.stored eq dis arg pair bottom retireTicket repairArm
      (.original a p big live)
  exact ⟨t,_,w,_,run,.live out apart ⟨housed,ready.root,ready.index⟩ paired,feeEq.symm ▸ cost⟩

theorem erase_visible (rates : Rates) (big : 256≤j) {cap fee n height : ℕ}
    (old : RootedChart hs j s frame (forest a) a cap fee)
    (arg : Argument s p) (seen : Visible a p live)
    (few : (Owner.removedLines a p live).card<2*rankBudget j)
    (limit : (Owner.removedLines a p live).card≤n) (depth : Nat.log 2 a.data.count≤height) :
    let b := (a.erase p big live).ret
    ∃t m w q,eraseTree.Runs s t w (s.size+w) ∧
      RootedChart hs j t frame (forest b) b m q ∧
      w+rates.fullCredit b q+13922*(Slot.Primary.Grove.packet (Owner.removedLines a p live) p).length≤
        rates.fullCredit a fee+highBudget rates hs j n height := by
  by_cases bottom : Owner.rankZero a p live
  · obtain ⟨t,m,w,q,call,ready,bill⟩ := erase_bottom rates big old arg bottom
    have len := JoinDelete.ReplyPath.reply_size
      (show p∈UpperChain (Owner.removedLines a p live) from seen)
    have small : (Owner.removedLines a p live).card=1 := by
      rw [Owner.removedLines,Owner.leaf_lines a p live bottom,Finset.card_singleton]
    refine ⟨t,m,w,q,call,ready,?_⟩
    unfold highBudget Rates.eraseBudget
    change _+13922*(JoinDelete.ReplyPath.reply _ p).length≤_
    omega
  exact erase_high rates big old arg seen bottom few limit depth

theorem from_hull (a : State hs baseHeap j) (p : Point) (live : p∈a.data.live)
    (seen : p∈UpperChain a.data.live) : Visible a p live := by
  apply mem_upperChain.mpr
  exact mem_vertexFinset.mp (JoinDelete.visible_in_child (Lifted.slot_subset a.data.frame _)
    (target_member a p live) (mem_vertexFinset.mpr (mem_upperChain.mp seen)))

/-- One program from entry to a queryable state, regardless of the arm
taken by its two tests. A hidden deletion is postponed inside its block. -/
theorem erase_any (rates : Rates) (big : 256≤j) {cap fee : ℕ}
    (old : RootedChart hs j s frame (forest a) a cap fee)
    (p : Point) (live : p∈a.data.live) (arg : Argument s p)
    (few : Visible a p live → (Owner.removedLines a p live).card<2*rankBudget j) :
    let b := (a.erase p big live).ret
    ∃t m w q,eraseTree.Runs s t w (s.size+w) ∧ Low hs j t frame b m q ∧
      (Visible a p live → RootedChart hs j t frame (forest b) b m q) ∧
      w+rates.fullCredit b q≤rates.fullCredit a fee+
        highBudget rates hs j (Owner.removedLines a p live).card (Nat.log 2 a.data.count) := by
  by_cases seen : Visible a p live
  · obtain ⟨t,m,w,q,call,ready,paid⟩ :=
      erase_visible rates big old arg seen (few seen) le_rfl le_rfl
    exact ⟨t,m,w,q,call,ready.low,fun _ => ready,(Nat.le_add_right _ _).trans paid⟩
  obtain ⟨t,m,w,q,call,ready,_,paid⟩ :=
    old.low.prune_paid_as rates p big live arg repairArm (fun h => (seen h).elim)
  refine ⟨t,m,w,q,call.peak_by_time,ready,fun h => (seen h).elim,?_⟩
  unfold highBudget Rates.eraseBudget
  omega

end Mixed

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
