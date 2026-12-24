module

public import DCH.Hull.ChartEpochTicketRootCycle
public import DCH.Hull.ChartEpochTicketFirstQueue
import Mathlib.Tactic

/-! Execute the first promoted visible deletion from the original cold store through the final publication and erasure. -/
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

theorem output_size {xs : List Request} {w peak : ℕ} (run : Runs s t w peak xs) :
    t.size≤peak := by
  induction xs generalizing s w with
  | nil => exact run.1 ▸ run.2.2
  | cons x xs ih =>
    obtain ⟨d,p⟩ := x
    obtain ⟨u,n,m,_,_,tail⟩ := run
    exact ih tail

theorem marked_full {cap fee : ℕ} {roots : Shape j} (old : RootedChart hs j s frame roots a cap fee)
    (live : p∈a.data.live) :
    ∃h c f A,s.heap=h ∪ frame ∧ h.Disjoint frame ∧ Marked a s h c f A roots ∧
      PairedRoot a.data.idx ∧ fee=c.potential f a.data.idx := by
  cases old with
  | initial => exact (Finset.notMem_empty _ live).elim
  | live heap dis mark pair => exact ⟨_,_,_,_,heap,dis,mark,pair,rfl⟩

def cycleBudget (r : Rates) (hs : Merger.Spec ops rep φ C) (j n : ℕ) :=
  (r.insertBudget hs+58744)*(n*(j+1))+r.eraseBudget hs j

def FirstCycle (hs : Merger.Spec ops rep φ C) (j : ℕ) (big : 256≤j)
    (s : Work 105) (ps : List Point) (p : Point) :=
  ∃t w,∃a : State hs baseHeap j,∃m q,
    Runs s t w (s.size+w) (insertions ps) ∧
    RootedChart hs j t s.heap (forest a) a m q ∧ a.data.live=ps.toFinset ∧ a.data.count=ps.length ∧
    ∃live : p∈a.data.live,∃u w' m' q' ys,
      let b := (a.erase p big live).ret
      eraseTree.Runs (nextRequest t p) u w' (s.size+w+w') ∧
      Low hs j u s.heap b m' q' ∧ RootedChart hs j u s.heap (forest b) b m' q' ∧
       b.data.live=ps.toFinset.erase p ∧ b.data.count=ps.length ∧
      ys.length<ps.length ∧ (∀U∈ys,p∈UpperChain U ∧ U⊆ps.toFinset) ∧
      w+w'+measured.fullCredit b q'+7000*remaining p ys+13922*(Slot.Primary.Grove.packet ps.toFinset p).length ≤
        measured.credit (startState hs j) 0+cycleBudget measured hs j ps.length

set_option maxRecDepth 4096 in
theorem first_cycle (hs : Merger.Spec ops rep φ C) (big : 256≤j)
    (few : degree j<2*rankBudget j) (old : Cold s j) (ps : List Point)
    (distinct : ps.Nodup) (len : ps.length=degree j) (p : Point) (seen : p∈UpperChain ps.toFinset) :
    FirstCycle hs j big s ps p := by
  obtain ⟨t,w,a,m,q,run,root,set_,count,paid⟩ :=
    forest_burst hs big old ps distinct (len ▸ few)
  rw [price_list] at paid
  have live : p∈a.data.live := set_.symm ▸ upperVertices_subset _ (mem_upperChain.mp seen)
  have eq := (promoted_lines a big (count.trans len) p live).trans set_
  have card := List.toFinset_card_of_nodup distinct
  have many : 1<(Owner.removedLines a p live).card := by
    rw [eq,card,len];exact (epoch_parameters big).1
  have visible : Visible a p live := by
    change p∈UpperChain (Owner.removedLines a p live)
    rw [eq];exact seen
  have size (X : Finset Point) (sub : X⊆ps.toFinset) : (UpperChain X).length≤ps.length := by
    rw [←card]
    simp only [UpperChain,List.length_mergeSort,Finset.length_toList]
    exact Finset.card_le_card fun _ h => sub (upperVertices_subset _ (mem_vertexFinset.mp h))
  have small : Owner.Solo.Short a p live := by
    unfold Owner.Solo.Short
    rw [eq]
    exact lt_of_le_of_lt (size _ (Finset.Subset.refl _)) (len ▸ few)
  have bound : (Owner.Solo.changed a p big live).length<2*rankBudget j := by
    rw [Owner.Solo.after_chain,eq]
    exact lt_of_le_of_lt (size _ (Finset.erase_subset _ _)) (len ▸ few)
  have limit : ps.length≤j := len.trans_le (epoch_scales big).2.2.2.2
  obtain ⟨h,c,f,A,heap,dis,mark,pair,fee⟩ := marked_full (root.argument p) live
  obtain ⟨u,m',w',q',ys,call,low,ready,_,power,sub,bill⟩ :=
    mark.erase_tree measured heap dis big (next_argument t p) visible (.inl many) small bound pair
  have depth := lt_of_lt_of_le Nat.lt_two_pow_self power
  rw [count] at depth
  obtain ⟨time,_⟩ := Slot.Primary.Grove.Upward.bounded (show ys.length≤j by omega) sub
  rw [eq] at time sub bill
  rw [card] at time
  rw [fee] at paid
  have exact_ := a.erase_ok p big live base_mono
  refine ⟨t,w,a,m,q,run,root,set_,count,live,u,w',m',q',ys,call.peak_by_time.mono le_rfl
    (Nat.add_le_add_right (output_size run) _),low,ready,?_,exact_.1.trans count,depth,sub,?_⟩
  · rw [exact_.2.1,set_]
  · unfold cycleBudget
    rw [Nat.add_mul]
    omega

theorem first_cycle_32 (hs : Merger.Spec ops rep φ C) (old : Cold s 256)
    (ps : List Point) (distinct : ps.Nodup) (len : ps.length=32)
    (p : Point) (seen : p∈UpperChain ps.toFinset) : FirstCycle hs 256 le_rfl s ps p :=
  first_cycle hs le_rfl (by decide) old ps distinct (len.trans (by decide)) p seen


end Mixed

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
