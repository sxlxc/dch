module

public import DCH.Hull.ChartEpochTicketLowStep
import Mathlib.Tactic

/-! Before the first carry all live owner paths are rank zero. Deletion preserves the rank list and the sentinel tree, including when the last live point disappears. -/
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

def SingleRank (a : State hs baseHeap j) : Prop :=
  a.data.frame.epoch.head.ranks.length≤1 ∧
    (a.data.frame.epoch.head.ranks.headD []).length=a.data.count

theorem single_start (hs : Merger.Spec ops rep φ C) (j : ℕ) : SingleRank (startState hs j) :=
  ⟨by change 0≤1;decide,rfl⟩

theorem SingleRank.slot (rank : SingleRank a) (limit : a.data.count+1<degree j) : HasSlot a := by
  unfold HasSlot
  rw [rank.2]
  exact limit

theorem SingleRank.push (rank : SingleRank a) (p : Point) (big : 256≤j) (room fresh)
    (limit : a.data.count+1<degree j) :
    SingleRank (a.add p big room fresh).ret := by
  obtain ⟨r,_,_,ranks,_⟩ := Slot.tagged_choice a p big room fresh
  have size := (a.add_ok p big room fresh base_mono).1
  have valid := rank.slot limit
  unfold HasSlot at valid
  unfold SingleRank at rank ⊢
  rw [ranks,size,←rank.2]
  cases eq : a.data.frame.epoch.head.ranks with
  | nil => exact ⟨le_rfl,rfl⟩
  | cons b bs =>
    rw [eq] at valid rank
    change b.length+1<degree j at valid
    rw [Kinetic.plan,ite_eq_left valid]
    exact ⟨rank.1,rfl⟩

theorem SingleRank.pull (rank : SingleRank a) (p : Point) (big : 256≤j) (live : p∈a.data.live) :
    SingleRank (a.erase p big live).ret := by
  unfold SingleRank
  rw [(Slot.erase_order a p big live).1,(a.erase_ok p big live base_mono).1]
  exact rank

theorem SingleRank.bottom (rank : SingleRank a) (p : Point) (live : p∈a.data.live) :
    Owner.rankZero a p live := by
  have member := Slot.target_active a p live
  have few := rank.1
  change Slot.target a p live∈a.data.frame.epoch.head.ranks.headD []
  cases eq : a.data.frame.epoch.head.ranks with
  | nil => simp [eq] at member
  | cons b bs =>
    rw [eq,List.length_cons] at few
    have tail : bs=[] := List.length_eq_zero_iff.mp (by omega)
    simpa [eq,tail] using member

theorem PairedRoot.remove (paired : PairedRoot a.data.idx)
    (p : Point) (big : 256≤j) (live : p∈a.data.live) (bottom : Owner.rankZero a p live) :
    PairedRoot (a.erase p big live).ret.data.idx := by
  have order := (erase_exact a p big live).index
  unfold Journal.publish at order
  rw [Owner.bottom_journal a p big live bottom] at order
  have tree : (a.erase p big live).ret.data.idx.tree=a.data.idx.tree := by rw [order];rfl
  obtain ⟨x,root,cache⟩ := paired
  exact ⟨x,by rw [tree];exact root,by rw [tree];exact cache⟩

def eraseRoom (j : ℕ) := 5+retireRoom j+reserve j

set_option maxRecDepth 4096 in
theorem Low.erase (old : Low hs j s frame a cap fee) (rank : SingleRank a) (p : Point)
    (big : 256≤j) (live : p∈a.data.live) (arg : Argument s p) :
    let b := (a.erase p big live).ret
    ∃t m w q,Terminal.erase.Runs s t w (cap+eraseRoom j+frame.keys.card) ∧
      Low hs j t frame b m q ∧ m≤cap+12 ∧ w+q≤fee+removePrice j := by
  cases old with
  | initial _ _ => exact (Finset.notMem_empty _ live).elim
  | live eq dis active paired =>
    have bottom := rank.bottom p live
    obtain ⟨t,k,g,e,n,run,heap,sep,new,_,_,size,paid⟩ :=
      active.erase_leaf eq dis p big live arg bottom
    refine ⟨t,_,n,_,run.mono le_rfl ?_,.live heap sep new (paired.remove p big live bottom),size,?_⟩
    · unfold eraseRoom;omega
    · unfold removePrice;omega

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
