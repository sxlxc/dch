module

public import DCH.Hull.ChartEpochTicketRead
import Mathlib.Tactic

/-! The two first-round query programs use a common scratch bank. They restore the edit registers and every heap field. -/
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


abbrev DeskState := Memory ((width+105)+26) 6
def inside (u : DeskState) : Work 105 := RegisterMap.gather (editLayout (width+105) 26) u
def readMax := ChartIndex.linked (operand 105 1) (d:=25) (L:=26) (by decide) SecondaryEpoch.vertical6
def readContact := ChartIndex.linked (operand 105 1) (d:=26) (L:=26) le_rfl SecondaryEpoch.contact6
def pathTime (j : ℕ) := 40*((36*baseHeap.factor+13)*j)
def readTime (j : ℕ) := 35+(SecondaryEpoch.verticalRate+79)*pathTime j+2
def touchTime (j : ℕ) := 20+(SecondaryEpoch.contactRate+68)*pathTime j+2

variable {u v : DeskState}

theorem inside_extra (u : DeskState) :
    (inside u).extra=ChartIndex.retained (K:=width+105) (L:=26) u := rfl

theorem RootedChart.change (old : RootedChart hs j s frame roots a cap fee)
    (heap : t.heap=s.heap) (regs : t.extra=s.extra) :
    RootedChart hs j t frame roots a cap fee := by
  cases old with
  | initial cold eq clear =>
    refine .initial ⟨?_,?_⟩ (heap.trans eq) clear
    · rw [regs];exact cold.level
    · rw [regs];exact cold.empty
  | live eq sep marked paired => exact .live (heap.trans eq) sep (marked.same regs) paired

theorem Readable.read_max (old : Readable a (inside u).heap ((inside u).extra (operand 105 1)))
    (big : 256≤j) (q : Ratio) (arg : Argument u (q.num,q.den)) :
    ∃v ans,readMax.Runs u v (readTime j) (u.size+pathTime j) ∧ v.heap=u.heap ∧
      (inside v).extra=(inside u).extra ∧
      PointReply v ans ∧ DirectionalAnswer a.data.live q.value ans := by
  obtain ⟨addr,img,tree,res⟩ := old
  have call := ChartIndex.linked_runs (operand 105 1) (d:=25) (L:=26) (by decide)
    SecondaryEpoch.vertical6 u _ arg (35+(SecondaryEpoch.verticalRate+79)*pathTime j)
    (pathTime j) (DirectionalAnswer a.data.live q.value)
  apply call
  intro z heap ptr num den
  have eq : z.heap=(inside u).heap := heap
  have rt : ChartIndex.Directory addr (Arena.project z.heap) (z.reg 0)
      (Sentinels.Symbolic.RecordKeys.Root.named a.book.tag a.data.idx.tree.root) := by
    change z.reg 0=(inside u).extra (operand 105 1) at ptr
    rw [ptr,eq];exact tree
  obtain ⟨t,ans,run,out,correct,mem⟩ :=
    SecondaryEpoch.vertical6_runs (a.data.queries big) q z addr img (Directory.atRoot _ rt)
      num den (eq.symm ▸ res)
  rw [show z.size=u.size by rw [Store.size,heap];rfl] at run
  exact ⟨t,ans,run,mem,by cases ans <;> exact out,correct⟩

def ContactResult (S : Finset Point) (p : Point) (r : Option Point) :=
  (Envelope.activity S p).Nonempty → BoundAnswer S p r

theorem RootedChart.read_max (old : RootedChart hs j (inside u) frame roots a cap fee)
    (big : 256≤j) (q : Ratio) (arg : Argument u (q.num,q.den)) :
    ∃v ans,readMax.Runs u v (readTime j) (u.size+pathTime j) ∧ v.heap=u.heap ∧
      RootedChart hs j (inside v) frame roots a cap fee ∧
      PointReply v ans ∧ DirectionalAnswer a.data.live q.value ans := by
  obtain ⟨v,ans,go,heap,regs,out⟩ := old.readable.read_max (u:=u) big q arg
  exact ⟨v,ans,go,heap,old.change heap regs,out⟩

theorem Readable.read_contact (old : Readable a (inside u).heap ((inside u).extra (operand 105 1)))
    (big : 256≤j) (p : Point) (arg : Argument u p) :
    ∃v ans,readContact.Runs u v (touchTime j) u.size ∧ v.heap=u.heap ∧
      (inside v).extra=(inside u).extra ∧
      PointReply v ans ∧ ContactResult a.data.live p ans := by
  obtain ⟨addr,img,tree,res⟩ := old
  have call := ChartIndex.linked_runs (operand 105 1) (d:=26) (L:=26) le_rfl
    SecondaryEpoch.contact6 u _ arg (20+(SecondaryEpoch.contactRate+68)*pathTime j)
    0 (ContactResult a.data.live p)
  apply call
  intro z heap ptr x y
  have eq : z.heap=(inside u).heap := heap
  have rt : ChartIndex.Directory addr (Arena.project z.heap) (z.reg 0)
      (Sentinels.Symbolic.RecordKeys.Root.named a.book.tag a.data.idx.tree.root) := by
    change z.reg 0=(inside u).extra (operand 105 1) at ptr
    rw [ptr,eq];exact tree
  obtain ⟨t,ans,run,mem,out,correct⟩ :=
    SecondaryEpoch.contact6_runs (a.data.queries big) p z addr img (Directory.atRoot _ rt)
      ⟨x,y⟩ (eq.symm ▸ res)
  rw [show z.size=u.size by rw [Store.size,heap];rfl] at run
  exact ⟨t,ans,run,mem,by cases ans <;> exact out,correct⟩

theorem RootedChart.read_contact (old : RootedChart hs j (inside u) frame roots a cap fee)
    (big : 256≤j) (p : Point) (arg : Argument u p) :
    ∃v ans,readContact.Runs u v (touchTime j) u.size ∧ v.heap=u.heap ∧
      RootedChart hs j (inside v) frame roots a cap fee ∧
      PointReply v ans ∧ ContactResult a.data.live p ans := by
  obtain ⟨v,ans,go,heap,regs,out⟩ := old.readable.read_contact (u:=u) big p arg
  exact ⟨v,ans,go,heap,old.change heap regs,out⟩

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
