module

public import DCH.Hull.ChartBucketRisePatchTicketShallow
public import DCH.Hull.ChartEpochTicketTreeWidth
import Mathlib.Tactic

/-! Sufficient conditions on a client update sequence. Insertions require capacity and freshness alone. The two cleanup bounds on deletion apply only to the old primary store. -/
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

variable {b : State hs baseHeap j} {src_ after oldFrame : Rows 6}
  {more : BlockImage j → Prop}


open Slot.Primary.Grove (Archived original)
open Slot.Primary.Grove.Historical (Fresh)
variable {past target : Archived rep j}


open Slot.Primary.Grove.Cleanup (perPath)
open LowHistory (Request issued)
open Mixed.Forest (Execution)
open DeferredEdits (suspended)
variable {big : 256≤j} {R T : Finset Point} {xs : List Request} {del : Bool}


open Parametric.Outer Kinetic.Tournament
open Mixed.Forest (Fits)
variable {S : Finset Point}

def MassBound (j n : ℕ) :=
  n≤j^4 ∨ ∃k,n<degree j^(k+1) ∧ degree j^k≤j^4

def Input (j : ℕ) (S R : Finset Point) (n : ℕ) : List Request → Prop
  | [] => True
  | (false,p)::xs => p∉S ∧ n+1≤2^(j+1) ∧ p∉R ∧
      Input j (Insert.insert p S) R (n+1) xs
  | (true,p)::xs => p∈S ∧ Fits j S.card n ∧ MassBound j n ∧
      Input j (S.erase p) (suspended (S.erase p) (Insert.insert p R)) n xs

theorem massBound_weight (a : State hs baseHeap j) (p : Point) (live : p∈a.data.live)
    (big : 256≤j) (bound : MassBound j a.data.count) :
    (a.data.frame.epoch.head.blocks.get (Slot.target a p live)).weight≤j^4 := by
  rcases bound with small|⟨k,few,cap₀⟩
  · let e := a.data.frame.epoch
    exact le_trans (show (a.data.frame.epoch.head.blocks.get (Slot.target a p live)).weight≤a.data.count
      from weight_le_history (BlockState.primary hs) e.shadow.layer e.valid.1 _ _ e.valid.2.1 _) small
  exact (Balance.weight_width a big p live few).trans cap₀

theorem fits_short (a : State hs baseHeap j) (p : Point) (live : p∈a.data.live)
    (big : 256≤j) (small : Fits j a.data.live.card a.data.count) :
    Owner.Solo.Short a p live := by
  refine lt_of_le_of_lt ?_ (small.target big a p live)
  simp only [UpperChain,List.length_mergeSort,Finset.length_toList]
  exact Finset.card_le_card fun _ h => upperVertices_subset _ (mem_vertexFinset.mp h)

theorem Input.enabled (ok : Input j a.data.live R a.data.count xs)
    (flat : Shallow (replay big a xs).data.idx) :
    Shallow a.data.idx ∧ Enabled big (j^4) a R xs := by
  induction xs generalizing a R with
  | nil => exact ⟨flat,.nil⟩
  | cons x xs ih =>
    obtain ⟨del,p⟩ := x
    cases del with
    | false =>
      obtain ⟨fresh,room,seen,tail⟩ := ok
      have valid := a.add_ok p big room fresh base_mono
      rw [replay,dite_eq_left (And.intro room fresh)] at flat
      obtain ⟨after,rest⟩ := ih (R:=R) (by rw [valid.2.1,valid.1];exact tail) flat
      rw [(add_exact a p big room fresh).index] at after
      unfold Journal.publish at after
      obtain ⟨before,clear⟩ := Shallow.before_batch (idx:=a.data.idx)
        (a:=(a.add p big room fresh).ret) (cs:=(emitAdd a p big room fresh).journal.ret) after
      exact ⟨before,.step (.add p room fresh seen (fun _ => clear)) rest⟩
    | true =>
      obtain ⟨live,small,mass,tail⟩ := ok
      have valid := a.erase_ok p big live base_mono
      rw [replay,dite_eq_left live] at flat
      obtain ⟨after,rest⟩ := ih (R:=suspended (a.data.live.erase p) (Insert.insert p R))
        (by rw [valid.2.1,valid.1];exact tail) flat
      rw [(erase_exact a p big live).index] at after
      unfold Journal.publish at after
      obtain ⟨before,clear⟩ := Shallow.before_batch (idx:=a.data.idx)
        (a:=(a.erase p big live).ret) (cs:=(emitErase a p big live).journal.ret) after
      exact ⟨before,.step (.erase p live (fun _ _ =>
        ⟨fits_short a p live big small,massBound_weight a p live big mass,clear⟩)) rest⟩

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
