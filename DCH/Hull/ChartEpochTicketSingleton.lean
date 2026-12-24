module

public import DCH.Hull.ChartEpochTicketFree
public import DCH.Hull.ChartEpochTicketRepeatPublish
import Mathlib.Tactic

/-! When rank zero has space, a legal insertion has exactly one publication. Its ticket is absent even if the point has been deleted before. -/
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

open Epoch.Group.Native

def HasSlot (a : State hs baseHeap j) :=
  (a.data.frame.epoch.head.ranks.headD []).length+1<degree j

set_option maxRecDepth 4096 in
theorem single_journal (a : State hs baseHeap j) (p : Point) (big : 256≤j) (room fresh)
    (slot : HasSlot a) :
    (emitAdd a p big room fresh).journal.ret=[.publish [] [singletonReport p]] := by
  have queue := queue_meaning a p big room fresh
  obtain ⟨_,choice,_⟩ := Slot.tagged_choice a p big room fresh
  dsimp only at queue choice
  have none_ : (a.data.frame.add p big room fresh).data.primary.births=[] := by
    rw [choice.births]
    unfold HasSlot at slot
    cases eq : a.data.frame.epoch.head.ranks with
    | nil => rfl
    | cons b bs =>
      rw [eq] at slot
      change b.length+1<degree j at slot
      rw [Outer.readJournal,ite_eq_left slot]
  rw [←queue,none_,added,List.map_nil,List.map_cons,List.map_nil,first_report]

open Buckets.Seek.Up (initialRoot initialCached)
def PairedRoot (idx : Buckets.Epoch) :=
  ∃x : Point,idx.tree.root=.live 1 (initialRoot emptyIndex (singletonReport x)) ∧
    Buckets.Seek.Cached idx.tree.extents 1 (initialRoot emptyIndex (singletonReport x))

open Sentinels.Symbolic (Leaf powers)
private theorem reflexive (x : Leaf) (tag : Point → ℕ) :
    (Sentinels.Symbolic.compare (powers tag) (.key x.atom) (.key x.atom)).ret=.eq := by
  obtain ⟨η,h⟩ := (Sentinels.Symbolic.compare_spec (a:=.key x.atom) (b:=.key x.atom)
    (d:=3) x.bound x.bound tag).2.exists
  exact (Sentinels.Symbolic.Page.is_eq h).mpr rfl

private theorem left_test (tag : Point → ℕ) :
    (Sentinels.Symbolic.compare (powers tag) (.key .bottom) (.separator .bottom .top)).ret=.lt := by
  obtain ⟨η,h⟩ := (Sentinels.Symbolic.compare_spec (a:=.key .bottom) (b:=.separator .bottom .top)
    (d:=3) trivial ⟨trivial,trivial⟩ tag).2.exists
  exact (Sentinels.Symbolic.Page.is_lt h).mpr (show (-1:ℝ)<(-1+1)/2 by norm_num)

private theorem right_test (tag : Point → ℕ) :
    (Sentinels.Symbolic.compare (powers tag) (.key .top) (.separator .bottom .top)).ret≠.lt := by
  obtain ⟨η,h⟩ := (Sentinels.Symbolic.compare_spec (a:=.key .top) (b:=.separator .bottom .top)
    (d:=3) trivial ⟨trivial,trivial⟩ tag).2.exists
  exact fun eq => (show ¬(1:ℝ)<(-1+1)/2 by norm_num) ((Sentinels.Symbolic.Page.is_lt h).mp eq)

theorem PairedRoot.found (paired : PairedRoot idx) (c : Config) (p : Point) :
    Buckets.Renew.Available c idx [singletonReport p] := by
  obtain ⟨x,root,cache⟩ := paired
  refine .inr ⟨0,_,root,cache,?_⟩
  intro k hit
  change k∈[Sentinels.Symbolic.Leaf.bottom,.top] at hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rw [Buckets.Seek.order_node,Buckets.Seek.order_leaf]
  rcases hit with rfl|rfl <;>
    simp only [initialRoot,Sentinels.Symbolic.pair,Sentinels.Symbolic.Page.link,
      Sentinels.Symbolic.Page.seek,Sentinels.Symbolic.Page.high,Sentinels.Symbolic.Page.low,
      Sentinels.Symbolic.entry,Buckets.First.low,Buckets.First.high,singletonReport,
      Leaf.atom,left_test,right_test,ite_true,ite_false]
  · exact reflexive .bottom _
  · exact reflexive .top _

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
