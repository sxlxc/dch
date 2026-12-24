module

public import DCH.Hull.ChartBucketRisePatchTicketClean
import Mathlib.Tactic

/-! Pass a nontrivial visible deletion from the owner lookup through the cleanup traversal and requeue. Charge the concrete path and expose the surviving source for the command loop. -/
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


open Slot.Primary
open Grove (Archived ArchivedForest)
open Grove.Cleanup (time space Bill)
variable {past : Archived rep j} {big : 256≤j} {live : p∈a.data.live}


set_option maxRecDepth 4096 in
theorem Stored.begin_clean
    (old : Stored a s own rest frame c f A q fb (StoredMarks a past))
    (p : Point) (big : 256≤j) (live : p∈a.data.live) (arg : Argument s p)
    (seen : Visible a p live) (high : ¬Owner.rankZero a p live)
    (small : Owner.Solo.Short a p live) :
    let target := Slot.target a p live
    let out := (a.erase p big live).ret
    let l := (Owner.Solo.prior a p live).length
    let report := Owner.revealed a p live
    let m := (Owner.Solo.changed a p big live).length
    ∃u after b bs r B,(bank.cleanup Owner.hidden).Runs s u
        ((Epoch.Registry.rate+48)*(j+1)+8*j+35*l+189*m+255+time report b bs+22*report.length)
        (s.size+cleanupRoom report b bs l m) ∧
      u.heap=after ∪ frame ∧ after.Disjoint frame ∧
      Buffer out a.data.idx (emitErase a p big live).journal.ret u after c f A B own q fb
        (StoredMarks out (Function.update past target r)) ∧
      Admission c c f (own ∪ rest) after ∧
      (∀i,u.extra (operand 105 i)=s.extra (operand 105 i)) ∧
      u.extra (degreeLane 105)=s.extra (degreeLane 105) ∧
      Settlement a past p live r b bs ∧
      time report b bs+22*report.length+((b::bs).map owed).sum+
        13834*report.length+13944*bs.length ≤ ((b::bs).map Bill.credit).sum+298 := by
  have eq : s.heap=(own ∪ rest) ∪ frame := by rw [Finmap.union_assoc];exact old.heap
  have dis : (own ∪ rest).Disjoint frame := (Finmap.disjoint_union_left ..).mpr
    ⟨((Finmap.disjoint_union_right ..).mp old.dis).2,old.ext⟩
  obtain ⟨scope,prior⟩ := old.housed
  obtain ⟨s₀,start,more,protected_,same,opened⟩ := prior.begin_tree_area big live eq dis arg seen high
  obtain ⟨u,b,bs,block,path,hold,done_,tally,bill⟩ := clean_queued opened small old.small old.cut
  have combined := more Owner.hidden _ _ _ _ path.runs
  rw [path.result] at combined
  have size := start.output_size
  obtain ⟨after,_,_,_,_,_,_,_,_,_,heap,sep,area,_,_,_,_,_,cmds⟩ := done_.pending
  obtain ⟨B,buf⟩ := borrow_queue old.cut cmds.original
  have copied : ∀i,(∀l,bank.saved l≠i) → wires.Outside i →
      i≠wires.header.live → i≠wires.header.points → i≠wires.header.arena →
      u.extra i=s.extra i :=
    fun i hi ho hl hp ha => (hold i hi).trans (protected_ i hi ho hl hp ha)
  refine ⟨u,after,b,bs,block,B,combined.mono ?_ ?_,heap,sep,buf,
    ⟨rfl,rfl,rfl,rfl,fun _ => Iff.rfl,fun _ _ => rfl,fun _ _ => rfl,
      fun i hi => (area i hi).trans (same i hi)⟩,
    protected_operands copied,protected_degree copied,tally,bill⟩
  · rw [Nat.add_mul];omega
  · unfold cleanupRoom;omega

theorem changed_bound (a : State hs baseHeap j) (p : Point) (big : 256≤j) (live : p∈a.data.live) :
    (Owner.Solo.changed a p big live).length≤
      (Owner.Solo.prior a p live).length+(Owner.revealed a p live).length := by
  rw [Owner.Solo.after_chain]
  let S := Owner.removedLines a p live
  let T := UpperChain (S.erase p)
  let R := Owner.revealed a p live
  change T.length≤(UpperChain S).length+R.length
  have nd : T.Nodup := (upperChain_increasing _).imp fun h e => h.ne (congrArg Prod.fst e)
  have sub : T.toFinset ⊆ (UpperChain S).toFinset ∪ R.toFinset := by
    intro q hq
    by_cases seen : q∈UpperChain S
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr seen)
    exact Finset.mem_union_right _ (List.mem_toFinset.mpr
      (List.mem_filter.mpr ⟨List.mem_toFinset.mp hq,decide_eq_true seen⟩))
  rw [←List.toFinset_card_of_nodup nd]
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)))

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
