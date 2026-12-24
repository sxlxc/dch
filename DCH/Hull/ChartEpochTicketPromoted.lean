module

public import DCH.Hull.ChartEpochTicketBottom
public import DCH.Hull.ChartEpochTicketCompact
import Mathlib.Tactic

/-! Trigger a real two-merger deletion at the first positive rank from cold storage. -/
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

private theorem unique_rank {ι : Type} {rs : List (List ι)} (len : rs.map List.length=[0,1]) :
    ∃i,rs=[[],[i]] := by
  rcases rs with _|⟨l,_|⟨r,rs⟩⟩
  · simp at len
  · simp at len
  simp only [List.map_cons,List.cons.injEq,List.map_eq_nil_iff,List.length_eq_zero_iff,
    List.length_eq_one_iff] at len
  obtain ⟨rfl,⟨i,rfl⟩,rfl⟩ := len
  exact ⟨i,rfl⟩

theorem promoted_rank (a : State hs baseHeap j) (big : 256≤j)
    (count : a.data.count=degree j) (p : Point) (live : p∈a.data.live) :
    a.data.frame.epoch.head.ranks=[[],[Slot.target a p live]] := by
  have pos := (epoch_parameters big).1
  have sizes := rank_sizes a (by omega)
  rw [count,digits,ite_eq_right (show degree j≠0 by omega),ite_eq_right (Nat.lt_irrefl _),
    Nat.sub_self] at sizes
  obtain ⟨i,rank⟩ := unique_rank sizes
  have active := Slot.target_active a p live
  simp [rank] at active
  rw [active]
  exact rank

theorem promoted_weight (a : State hs baseHeap j) (big : 256≤j)
    (count : a.data.count=degree j) (p : Point) (live : p∈a.data.live) :
    (a.data.frame.epoch.head.blocks.get (Slot.target a p live)).weight=degree j := by
  have same := a.data.frame.epoch.valid.2.1.2
  change mass (BlockState.primary hs).weight
    (rankData a.data.frame.epoch.head.blocks.get a.data.frame.epoch.head.ranks)=a.data.count at same
  rw [promoted_rank a big count p live,count] at same
  simp only [rankData,mass,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,
    List.append_nil,List.nil_append,List.sum_cons,List.sum_nil,Nat.add_zero] at same
  exact same

theorem promoted_only (a : State hs baseHeap j) (big : 256≤j)
    (count : a.data.count=degree j) (p : Point) (live : p∈a.data.live) :
    ∀r∈a.data.frame.epoch.head.ranks.flatten,r=Slot.target a p live := by
  simp [promoted_rank a big count p live]

theorem promoted_lines (a : State hs baseHeap j) (big : 256≤j)
    (count : a.data.count=degree j) (p : Point) (live : p∈a.data.live) :
    Owner.removedLines a p live=a.data.live := by
  refine Finset.Subset.antisymm (Lifted.slot_subset a.data.frame _) ?_
  intro q mem
  have eq := promoted_only a big count p live _ (Slot.target_active a q mem)
  rw [Owner.removedLines,←eq]
  exact target_member a q mem

theorem marked_live (old : RootedChart hs j s frame roots a cap fee)
    (live : p∈a.data.live) :
    ∃h c f A,s.heap=h ∪ frame ∧ h.Disjoint frame ∧ Marked a s h c f A roots ∧
      PairedRoot a.data.idx := by
  cases old with
  | initial => exact (Finset.notMem_empty _ live).elim
  | live eq dis active pair => exact ⟨_,_,_,_,eq,dis,active,pair⟩

/-- The first deletion runs on the returned heap of the insertion sequence.
There is no supplied slot, occurrence, join, path or replacement packet. -/
def FirstDescent (hs : Merger.Spec ops rep φ C) (j : ℕ) (big : 256≤j)
    (s : Work 105) (ps : List Point) (p : Point) :=
  ∃t w,∃a : State hs baseHeap j,∃m q,
    Runs s t w (spaceRate measured hs*2^j+s.heap.keys.card) (insertions ps) ∧
    RootedChart hs j t s.heap (forest a) a m q ∧ a.data.live=ps.toFinset ∧
    a.data.count=ps.length ∧
    w+measured.fullCredit a q≤measured.credit (startState hs j) 0+
        measured.insertBudget hs*(ps.length*(j+1)) ∧
    ∃live : p∈a.data.live,∃u r n c f scope A,∃I J : Merger.Inputs,∃work,
      bank.toBottom.Runs (nextRequest t p) u work (t.size+ps.length+8*(I.report J).length) ∧
      bank.Bottom a p big live r u s.heap c f scope A n I J ∧
      n+1<ps.length ∧
      work+potential J≤potential I+(Epoch.Registry.rate+2247)*(j+1)

private theorem allowance {w h t k n j len b : ℕ} (paid :
    w+h=t+b*(j+1)+8*j+35*k+45*n+2159) (size : k≤len) (depth : n+1<len) (width : len≤j) :
    w+h≤t+(b+2247)*(j+1) := by rw [Nat.add_mul];omega

set_option maxRecDepth 4096 in
theorem first_descent (hs : Merger.Spec ops rep φ C) (big : 256≤j)
    (few : degree j<2*rankBudget j) (old : Cold s j) (ps : List Point)
    (distinct : ps.Nodup) (len : ps.length=degree j) (p : Point) (seen : p∈UpperChain ps.toFinset) :
    FirstDescent hs j big s ps p := by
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
  obtain ⟨u,r,n,I,J,step,done_,depth,_,bill⟩ :=
    staged.toBottom big live heap dis (next_argument t p) visible many
  rw [count] at depth
  have limit : ps.length≤j := len.trans_le (epoch_scales big).2.2.2.2
  exact ⟨t,w,a,m,q,run,root,set_,count,paid,live,u,r,n,c,f,scope,A,I,J,_,step.mono le_rfl
    (Nat.add_le_add_right (Nat.add_le_add_left size _) _),done_,depth,allowance bill size depth limit⟩

theorem first_descent_32 (hs : Merger.Spec ops rep φ C) (old : Cold s 256)
    (ps : List Point) (distinct : ps.Nodup) (len : ps.length=32)
    (p : Point) (seen : p∈UpperChain ps.toFinset) : FirstDescent hs 256 le_rfl s ps p :=
  first_descent hs le_rfl (by decide) old ps distinct (len.trans (by decide)) p seen

end Mixed
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
