module

public import DCH.Hull.ChartEpochTicketFirstReturn
public import DCH.Hull.ChartEpochTicketRootTrack
import Mathlib.Tactic

/-! One call from the empty base chart through the first promoted root edit and its protected journal. -/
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

def FirstQueue (hs : Merger.Spec ops rep φ C) (j : ℕ) (big : 256≤j)
    (s : Work 105) (ps : List Point) (p : Point) :=
  ∃t w,∃a : State hs baseHeap j,∃m q,
    Runs s t w (spaceRate measured hs*2^j+s.heap.keys.card) (insertions ps) ∧
    RootedChart hs j t s.heap (forest a) a m q ∧ a.data.live=ps.toFinset ∧
    a.data.count=ps.length ∧
    w+measured.fullCredit a q≤measured.credit (startState hs j) 0+
        measured.insertBudget hs*(ps.length*(j+1)) ∧
    ∃live : p∈a.data.live,∃u r n c f scope A ys price work,
      bank.toQueue.Runs (nextRequest t p) u work (t.size+ps.length+14*(ps.length*j)+2*(Slot.Primary.Grove.packet ps.toFinset p).length+5*ps.length+2) ∧
      bank.EmittedRoot a p big live r u s.heap c f scope A n ys price ∧
      n+1<ps.length ∧ ys.length=n+1 ∧
      bank.PreparedQueue a p big live u s.heap c f A ∧
      w+work+measured.fullCredit a q+7000*remaining p ys+13922*(Slot.Primary.Grove.packet ps.toFinset p).length ≤
        measured.credit (startState hs j) 0+
        (measured.insertBudget hs+58744)*(ps.length*(j+1))+(Epoch.Registry.rate+831)*(j+1)


set_option maxRecDepth 4096 in
theorem first_queue (hs : Merger.Spec ops rep φ C) (big : 256≤j)
    (few : degree j<2*rankBudget j) (old : Cold s j) (ps : List Point)
    (distinct : ps.Nodup) (len : ps.length=degree j) (p : Point) (seen : p∈UpperChain ps.toFinset) :
    FirstQueue hs j big s ps p := by
  obtain ⟨t,w,a,m,q,run,root,set_,count,paid,live,u,r,n,c,f,scope,A,ys,price,work,
    step,done_,depth,path,_,bill⟩ := first_return hs big few old ps distinct len p seen
  have eq := (promoted_lines a big (count.trans len) p live).trans set_
  have card := List.toFinset_card_of_nodup distinct
  have size (X : Finset Point) (sub : X⊆ps.toFinset) : (UpperChain X).length≤ps.length := by
    rw [←card]
    simp only [UpperChain,List.length_mergeSort,Finset.length_toList]
    exact Finset.card_le_card fun _ h => sub (upperVertices_subset _ (mem_vertexFinset.mp h))
  have small : Owner.Solo.Short a p live := by
    unfold Owner.Solo.Short
    rw [eq]
    exact lt_of_le_of_lt (size _ (Finset.Subset.refl _)) (len ▸ few)
  have bound : (Owner.Solo.changed a p big live).length≤ps.length := by
    rw [Owner.Solo.after_chain,eq]
    exact size _ (Finset.erase_subset _ _)
  have limit : ps.length≤j := len.trans_le (epoch_scales big).2.2.2.2
  obtain ⟨v,queue,_,_,delivered⟩ := done_.enqueue small
  rw [eq] at queue
  have both := Routine.seq_runs (port 0) step queue
  have cap := step.output_size
  refine ⟨t,w,a,m,q,run,root,set_,count,paid,live,v,r,n,c,f,scope,A,ys,price,_,
    both.mono le_rfl (by omega),delivered,depth,path,delivered.prepare,?_⟩
  rw [Nat.add_mul (Epoch.Registry.rate)] at bill ⊢
  omega

theorem first_queue_32 (hs : Merger.Spec ops rep φ C) (old : Cold s 256)
    (ps : List Point) (distinct : ps.Nodup) (len : ps.length=32)
    (p : Point) (seen : p∈UpperChain ps.toFinset) : FirstQueue hs 256 le_rfl s ps p :=
  first_queue hs le_rfl (by decide) old ps distinct (len.trans (by decide)) p seen

end Mixed
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
