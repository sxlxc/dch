module

public import DCH.Hull.ChartEpochTicketCarry
public import DCH.Hull.ChartEpochTicketPaired
import Mathlib.Tactic

/-! Control the chain of every newly joined block from the live set. This bound is independent of historical weight, the number of empty blocks and the length of the carry. -/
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

open Epoch.Group
open Parametric.Outer
open Kinetic.Tournament

private theorem birth_size {vs end_ : List (Catalog.View (rankBudget j))} {bs : List (Birth rep)}
    {zs : List Promotion} {S : Finset Point} (st : CarryStages vs bs zs end_)
    (valid : ∀ b∈bs,b.Valid hs) (sub : covered vs⊆S) :
    ∀b∈bs,b.chain.length≤S.card := by
  induction st with
  | stop => simp
  | @join birth z births js final old frame fresh live same selected output rank prev issued tail ih =>
    have all_ := merged_covered old frame fresh same
    have sub' : covered (fresh::frame)⊆S := all_ ▸ sub
    intro b hb
    rcases List.mem_cons.mp hb with rfl|m
    · have chain := (valid _ List.mem_cons_self).2.2.2.1
      rw [chain,output]
      simp only [UpperChain,List.length_mergeSort,Finset.length_toList]
      apply Finset.card_le_card
      intro p mem
      exact sub' (mem_covered.mpr ⟨fresh,List.mem_cons_self,
        upperVertices_subset _ (mem_vertexFinset.mp mem)⟩)
    · exact ih (fun x hx => valid x (.tail _ hx)) sub' b m

theorem add_size (a : State hs baseHeap j) (p : Point) (big : 256≤j) (room fresh) :
    let z := a.data.frame.add p big room fresh
    ∀x∈Native.added p z.data.primary.births,x.2.length≤a.data.live.card+1 := by
  let f := a.data.frame
  let z := f.add p big room fresh
  let P := BlockState.primary hs
  obtain ⟨seed,line,one,st⟩ := add_stages f p big room fresh
  have src := (add_origin hs f.store (degree j) (rankBudget j) p z.data z.returned).1
  have events := birth_origin hs f.epoch.head (degree j) p z.data.primary src
  have apart := Lifted.add_apart f p fresh
  have all_ := (journal_ok hs (degree j) 0 (P.singleton p).ret _ apart
    (le_of_eq (P.leaf_weight p).symm) f.epoch.valid.1.positive).2.1
  have proper : ∀b∈z.data.primary.births,b.Valid hs := events ▸ all_
  have sub : covered (seed::f.store.views f.valid)⊆Insert.insert p a.data.live := by
    rw [covered_cons,frame_covered,line,Finset.singleton_union]
  intro _ x hx
  rcases List.mem_cons.mp hx with rfl|m
  · exact Nat.le_add_left 1 _
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp m
    have le := birth_size st proper sub b hb
    rw [Finset.card_insert_of_notMem fresh] at le
    exact le

def ShortQueue (j : ℕ) (cs : List SCall) :=
  ∀cmd∈cs,∃ ids ps,cmd=.publish ids (Writer.reports (rankBudget j) ps) ∧ ps.length<2*rankBudget j

theorem ShortQueue.add (a : State hs baseHeap j) (p : Point) (big : 256≤j) (room fresh)
    (few : a.data.live.card+1<2*rankBudget j) :
    ShortQueue j (emitAdd a p big room fresh).journal.ret := by
  have queue := Native.queue_meaning a p big room fresh
  dsimp only at queue
  rw [←queue]
  intro cmd hc
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hc
  exact ⟨_,x.2,rfl,lt_of_le_of_lt (add_size a p big room fresh x hx) few⟩

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
