module

public import DCH.Hull.ChartEpochTicketPromoted
public import DCH.Hull.ChartEpochTicketRootReturn
public import DCH.Hull.ChartSlotGroveLiftBudget
import Mathlib.Tactic

/-! The first deletion in a promoted block, through the root. All input slots and parent paths come from the heap produced by insertion. Both work and peak include the registry, packet copies and the physical return. -/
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

namespace Mixed

open Slot.Primary.SingletonEdit.Join (potential)
variable {live : p∈a.data.live} {roots : Shape j}


open Slot.Primary.Grove (Window)
open Slot.Primary.Grove.Upward (output)
open JoinDelete.ReplyPath (remaining)

def FirstReturn (hs : Merger.Spec ops rep φ C) (j : ℕ) (big : 256≤j)
    (s : Work 105) (ps : List Point) (p : Point) :=
  ∃t w,∃a : State hs baseHeap j,∃m q,
    Runs s t w (spaceRate measured hs*2^j+s.heap.keys.card) (insertions ps) ∧
    RootedChart hs j t s.heap (forest a) a m q ∧ a.data.live=ps.toFinset ∧
    a.data.count=ps.length ∧
    w+measured.fullCredit a q≤measured.credit (startState hs j) 0+
        measured.insertBudget hs*(ps.length*(j+1)) ∧
    ∃live : p∈a.data.live,∃u r n c f scope A ys price work,
      bank.toRoot.Runs (nextRequest t p) u work (t.size+ps.length+14*(ps.length*j)+2*(Slot.Primary.Grove.packet ps.toFinset p).length) ∧
      bank.ReturnedRoot a p big live r u s.heap c f scope A n ys price ∧
      n+1<ps.length ∧ ys.length=n+1 ∧
      (∃dir node L before,Window dir p ps.toFinset node (output (desk (bank.gather u)) L) ∧
        (∀q∈ps.toFinset,Slot.Primary.Grove.Upward.readable dir L q) ∧
        Slot.Primary.Grove.Upward.External dir before L (Slot.Primary.Grove.packet ps.toFinset p)
          ((desk (bank.gather u)).reg 2)) ∧
      w+work+measured.fullCredit a q+7000*remaining p ys+13944*(Slot.Primary.Grove.packet ps.toFinset p).length ≤
        measured.credit (startState hs j) 0+
        (measured.insertBudget hs+58744)*(ps.length*(j+1))+(Epoch.Registry.rate+445)*(j+1)

private theorem allowance_root {w t k l a b j m n q r u v : ℕ}
    (paid : w+k≤m+a*(l*(j+1))) (charge : t+7000*u+13944*v≤58744*(l*(j+1))+296)
    (work : r=b*(j+1)+8*j+35*n+106+t) (prior : n≤l) (limit : l≤j)
    (before : q=k) :
    w+r+q+7000*u+13944*v≤m+(a+58744)*(l*(j+1))+(b+445)*(j+1) := by
  rw [Nat.add_mul,Nat.add_mul b]
  omega

set_option maxRecDepth 4096 in
theorem first_return (hs : Merger.Spec ops rep φ C) (big : 256≤j)
    (few : degree j<2*rankBudget j) (old : Cold s j) (ps : List Point)
    (distinct : ps.Nodup) (len : ps.length=degree j) (p : Point) (seen : p∈UpperChain ps.toFinset) :
    FirstReturn hs j big s ps p := by
  obtain ⟨t,w,a,m,q,run,root,set_,count,paid⟩ :=
    forest_space hs big old ps distinct (len ▸ few)
  have live : p∈a.data.live := set_.symm ▸ upperVertices_subset _ (mem_upperChain.mp seen)
  have eq := (promoted_lines a big (count.trans len) p live).trans set_
  have card := List.toFinset_card_of_nodup distinct
  have many : 1<(Owner.removedLines a p live).card := by
    rw [eq,card,len];exact (epoch_parameters big).1
  have visible : Visible a p live := by
    change p∈UpperChain (Owner.removedLines a p live)
    rw [eq];exact seen
  have size : (Owner.Solo.prior a p live).length≤ps.length := by
    change (UpperChain (Owner.removedLines a p live)).length≤_
    rw [eq,←card]
    simp only [UpperChain,List.length_mergeSort,Finset.length_toList]
    exact Finset.card_le_card fun _ h => upperVertices_subset _ (mem_vertexFinset.mp h)
  obtain ⟨h,c,f,A,heap,dis,mark,_⟩ := marked_live (root.argument p) live
  obtain ⟨scope,staged⟩ := mark.stored
  obtain ⟨u,r,n,ys,price,step,_,done_,power,_,_,path,sub,bill⟩ :=
    staged.toRoot big live heap dis (next_argument t p) visible (.inl many)
  have depth := lt_of_lt_of_le Nat.lt_two_pow_self power
  rw [count] at depth
  have limit : ps.length≤j := len.trans_le (epoch_scales big).2.2.2.2
  obtain ⟨time,space⟩ := Slot.Primary.Grove.Upward.bounded
    (show ys.length≤j by omega) sub
  rw [eq,card] at time space
  rw [eq] at bill
  obtain ⟨dir,node,L,_,_,_,_,_,win,_,_,read,_,_,external⟩ := done_.output
  rw [eq] at win read external step
  refine ⟨t,w,a,m,q,run,root,set_,count,paid,live,u,r,n,c,f,scope,A,ys,price,_,
    step.mono le_rfl ?_,done_,depth,path,⟨_,_,_,_,win,read,external⟩,?_⟩
  · change t.size+_+_+_≤_
    omega
  · exact allowance_root paid (bill.trans (Nat.add_le_add_right time 296)) rfl size limit rfl

theorem first_return_32 (hs : Merger.Spec ops rep φ C) (old : Cold s 256)
    (ps : List Point) (distinct : ps.Nodup) (len : ps.length=32)
    (p : Point) (seen : p∈UpperChain ps.toFinset) : FirstReturn hs 256 le_rfl s ps p :=
  first_return hs le_rfl (by decide) old ps distinct (len.trans (by decide)) p seen

end Mixed
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
