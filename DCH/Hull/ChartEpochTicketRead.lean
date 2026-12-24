module

public import DCH.Hull.ChartEpochTicketRooted
public import DCH.Hull.ChartQueryPorts
import Mathlib.Tactic

/-! Read the directory and the mutable residents directly in the heap returned by an epoch edit. -/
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


open VerticalFold (SmallReply smallPort)
open IntervalTree.BTree.Addressed.DirectoryMachine (Ratio)
open Incremental.ResidentBase (Image)
variable {cap fee : ℕ} {roots : Shape j}


def Readable (a : State hs baseHeap j) (h : Rows 6) (root : Word) : Prop :=
  ∃addr image,ChartIndex.Directory addr (Arena.project h) root
    (Sentinels.Symbolic.RecordKeys.Root.named a.book.tag a.data.idx.tree.root) ∧
    SecondaryEpoch.Residents h a.data.idx addr image

theorem Serving.readable (old : Serving a s h c f A) (eq : s.heap=h ∪ frame) :
    Readable a s.heap (s.extra (operand 105 1)) := by
  obtain ⟨_,_,archive,_⟩ := old.index.expand
  have keep : Preserves h s.heap := by
    intro i row rd
    rw [eq,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd)]
    exact rd
  have data := (Buckets.LeafPage.lift_archive archive keep).index
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,layout,_⟩ := old.active
  obtain ⟨_,dir,kept,_⟩ := data.routing.rows
  have tree := dir.mono kept
  rw [layout.ranks.tag] at tree
  rw [old.root]
  exact ⟨_,_,tree,data.residents⟩

theorem Low.readable (old : Low hs j s frame a cap fee) :
    Readable a s.heap (s.extra (operand 105 1)) := by
  cases old with
  | initial cold eq =>
    refine ⟨id,fun _ => Incremental.ResidentBase.emptyImage,?_,?_⟩
    · exact cold.empty _ (by
        intro e
        have bad := congrArg Fin.val e
        change (high 1).val=width+_ at bad
        have h := (high 1).isLt
        change (high 1).val<width at h
        omega)
    · intro i hi
      exact (List.not_mem_nil hi).elim
  | live eq _ active _ => exact active.readable eq

theorem RootedChart.readable (old : RootedChart hs j s frame roots a cap fee) :
    Readable a s.heap (s.extra (operand 105 1)) := old.low.readable

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
