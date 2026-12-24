module

public import DCH.Hull.ChartBucketRisePatchTicketSeed
import Mathlib.Tactic

/-! The first indexed insertion calls the same driver as later publications. Its returned editor retains the mutable page, source rows and protected block image. -/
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


namespace Mutable
open Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor (Endpoint)
open Buckets.Renew.JournalAdapter.InPlace (degreeLane)
open Buckets.Renew.JournalAdapter.InPlace.Unified (Available Accepts command_runs)
variable {keep : BlockImage j → Prop} {N : ℕ}
local notation "IP" => Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort.Published
local notation "amount" => Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort.amount
local notation "capacity" => Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort.capacity


def create := Routine.seq (port 0) (handoff wires.add bank.insert) openEditor

def firstCharge (j front clock : ℕ) :=
  (Epoch.Registry.rate+2169)*(j+1)+80075*front+1592+
    Buckets.Stream.cost navTime j 1 1 0+(rate keyTime navTime+21)*clock+48*(j+1)+13

private theorem front_charge {x y a b c d t e : ℕ} (paid : t+e≤a+b+c+d) :
    x+y+1591+1+t+e≤x+y+1592+a+b+c+d := by omega

set_option maxRecDepth 4096 in
theorem create_with (hs : Merger.Spec ops rep φ C) (cold_ : Cold s j)
    (p : Point) (big : 256≤j) (arg : Argument s p)
    {src₀ dst₀ : Shape j} (room fresh)
    (empty : ∀d db m H,src₀ d db m H)
    (carry : Carries (startState hs j) p big room fresh src₀ dst₀) :
      let a := startState hs j
      let b := (a.add p big room fresh).ret
      let front := (emitAdd a p big room fresh).primary
      let clock := (one b emptyIndex (.publish [] [singletonReport p])).time
      ∃t next rest d g B q fb n,
        create.Runs s t n (s.size+n) ∧
        t.heap=(next ∪ rest) ∪ s.heap ∧ (next ∪ rest).Disjoint s.heap ∧
        Stored b t next rest s.heap d g B q fb (BlockImage.satisfies dst₀) ∧
        Layer mutableBase j b.data.idx b.book.tag (Arena.project (next ∪ rest)) d.root ∧
        b.data.idx.tree=Buckets.First.target emptyIndex (singletonReport p) ∧
        n+d.potential g b.data.idx ≤ firstCharge j front clock := by
  let a := startState hs j
  obtain ⟨r,h,c,_,begin_,heap,dis,old,cmds,_,blank,nil_,sideNil,_,zero⟩ :=
    cold_.begin_with hs p big arg room fresh empty carry
  let b := (a.add p big room fresh).ret
  have journal := seed_journal hs p big room fresh
  rw [journal] at old cmds
  obtain ⟨_,_,isolated⟩ := seed_isolated cmds blank nil_ sideNil
  have final : b.data.idx=(one b emptyIndex (.publish [] [singletonReport p])).ret.data := by
    have id := (add_exact a p big room fresh).index
    unfold Journal.publish at id
    rw [journal] at id
    exact id
  have history := add_entry (pre:=[]) (ids:=[]) (rs:=[singletonReport p]) (tail:=[]) a p big room fresh journal
  have ok := old.seed_legal history

  obtain ⟨t,next,rest,d,g,B,q,n,run,out,apart,done,layer_,pair,paid⟩ :=
    seedEditor_runs isolated heap dis blank zero old.root ok rfl rfl big final
  have full := Routine.seq_runs (port 0) begin_ run
  exact ⟨t,next,rest,d,g,B,q,_,_,full.peak_by_time,out,apart,done,layer_,pair,front_charge paid⟩

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
