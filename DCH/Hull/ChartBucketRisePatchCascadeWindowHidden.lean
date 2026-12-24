module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowVisible
public import DCH.Hull.ChartBucketRisePatchCascadeLogRemove
import Mathlib.Tactic

/-! The hidden and rank-zero exits preserve the chunk labels of all remaining visible occurrences. -/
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


local notation "WideStore" => JournalAdapter.InPlace.Expanded.Wide
local notation "narrow" => JournalAdapter.InPlace.Expanded.project
local notation "mapped" => JournalAdapter.InPlace.Expanded.regs 105
variable {wide : WideStore 105} {tag : Word}
open Grove.Cleanup (Log perPath)

theorem retire_stamped (a : State hs baseHeap j) (p : Point) (big live)
    (low : Owner.rankZero a p live) : Retiring a p big live (Stamped a past)
      (Stamped (a.erase p big live).ret (Owner.retireArchive a past p big live)) := by
  intro im start
  refine ⟨past,start.1.1,?_⟩
  intro k z M next held trees
  have sub := Owner.bottom_empty a p big live low
  exact ⟨⟨trees,(marks_erase start.1.2 start.1.1.1 p big live _
    (sub.symm ▸ Finset.empty_subset _)).kept held⟩,start.2.bottom big low⟩

set_option maxRecDepth 4096 in
theorem Stored.begin_window_hidden
    (stored : Stored a s own rest frame c f A q fb (Stamped a past))
    (p : Point) (big : 256≤j) (live : p∈a.data.live) (arg : Argument s p)
    (miss : ¬Visible a p live) :
    let b := (a.erase p big live).ret
    let plan := emitErase a p big live
    ∃r after B,(bank.cleanup Owner.hidden).Runs s r
      (Epoch.Registry.rate*(j+1)+62) (s.size+1) ∧
      r.heap=after ∪ frame ∧ after.Disjoint frame ∧
      Buffer b a.data.idx plan.journal.ret r after c f A B own q fb (Stamped b past) ∧
      Admission c c f (own ∪ rest) after ∧
      (∀i,r.extra (operand 105 i)=s.extra (operand 105 i)) ∧
      r.extra (degreeLane 105)=s.extra (degreeLane 105) := by
  have eq : s.heap=(own ∪ rest) ∪ frame := by rw [Finmap.union_assoc];exact stored.heap
  have dis : (own ∪ rest).Disjoint frame := (Finmap.disjoint_union_left ..).mpr
    ⟨((Finmap.disjoint_union_right ..).mp stored.dis).2,stored.ext⟩
  obtain ⟨scope,prior⟩ := stored.housed
  obtain ⟨v,addr,d,entry,_⟩ := prior.equipped.ready
  obtain ⟨t,k,run,heap,away,_,pres,_,_,output⟩ := wires.erase_detail s eq dis entry p big live arg
  obtain ⟨u,read_,same,regs,_⟩ := recover_runs t heap output
  have ok : Passed.Covered bank a p u k frame c f scope A (Shared own q (Stamped a past)) :=
    ⟨same.trans heap,away,s,_,t,eq,dis,prior,arg,run.mono le_rfl (Nat.le_add_right ..),pres,same,regs⟩
  obtain ⟨v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,i,post,hit,coord,old,safe,kept,fleet,input,trees⟩ :=
    Passed.covered_ranks big live ok
  have forest := trees.1.1.1
  have marks := trees.1.1.2
  have labels := trees.1.2
  let y := bank.gather (loaded wires u)
  obtain ⟨full,row,z,inner_,next,call,num,priorCut,lay,before,_,apart,after_,free,edit,held,queue,pins⟩ :=
    registeredStampedHidden_fixed a p big live cleanArm old post.indexed.unique hit coord input miss
  have go := (bank.branchCases_runs (t:=u) Owner.hidden cleanArm call).mono (show _≤54 by omega)
    (max_le (Nat.le_add_right ..) (le_refl (u.size+1)))
  have changed := Repointed.of_split before after_ free edit.rewrite.keys
  obtain ⟨after,cut,contacts,stable⟩ := changed.restore safe ok.heap ok.disjoint (area post) hit old.contacts
  have transfer := changed.trim ok.heap ok.disjoint cut.split
  have update := old.ranks.stamped (y:=(a.erase p big live).ret) priorCut rfl num lay before
    apart after_ free pins edit
  obtain ⟨trim,separate⟩ := update.trim (bank.save_retained u full after) cut
  obtain ⟨now,stable_⟩ := transfer.residents fleet
  have shared := shared_repointed stored.small trees.2 kept fleet ok.heap changed
  have spare : Spared H w mate H z mate := ⟨(outside_more held H mate).spare⟩
  have protect := transfer.archive kept ok.heap ok.disjoint before after_ cut.split spare
  rw [priorCut] at protect
  have updated := (marks.clear forest.1 old.ranks.cells live edit).hidden big live held
  have stamped : Owner.Marker.Marked (a.erase p big live).ret g next := by
    intro i hi b hb
    constructor
    intro x hx
    obtain ⟨row,rd,tag⟩ := (labels.hidden big miss _ hi _ hb).label _ hx
    obtain ⟨v,found,kept⟩ := edit.keep rd
    exact ⟨v,found,(kept 3 (by decide)).trans tag⟩
  have extra := protect.borrow trim.read trim.apart separate now.away
  have track := bank.track post stable (level_of_layout lay)
  have actual : ReadyQueue c (fixedRows H z mate) row
      ((bank.save u full).extra (bank.saved 19)) (emitErase a p big live).journal.ret := by
    rw [bank.save_private _ (by decide) (by decide) (by decide)]
    exact queue
  have readable := actual.more (Buckets.PairPage.mask_keep z (packedRows H mate))
  have code := Routine.seq_runs (port 0) run (Routine.seq_runs (port 0) read_ go)
  have top := run.output_size
  have sett := read_.output_size
  have copied : ∀i,(∀l,bank.saved l≠i) → wires.Outside i →
      i≠wires.header.live → i≠wires.header.points → i≠wires.header.arena →
      (bank.save u full).extra i=s.extra i :=
    fun i off tree l points arena => (bank.save_kept i off).trans (by rw [regs];exact pres i tree l points arena)
  have identity : row=fb := Option.some.inj (protect.cut fb stored.cut)
  refine ⟨bank.save u full,after,borrowed A (fixedRows H z mate) row,
    code.mono (by omega) (by omega),cut.split,cut.apart,
    ⟨older_kept protect extra,congrArg some identity,
      ⟨now.joint,now.align,now.valid,now.distinct,v,addr,td,dir,table,ids,x,z,H,mate,
        row,next,g,track,trim,separate,contacts,now.away,extra,
        ⟨⟨⟨forest.hidden p big live miss,updated⟩,stamped⟩,shared⟩,readable⟩,?_⟩,
    ⟨rfl,rfl,rfl,rfl,fun _ => Iff.rfl,fun _ _ => rfl,fun _ _ => rfl,?_⟩,
    protected_operands copied,protected_degree copied⟩
  · rw [←identity]
    exact actual.more (packet_kept shared)
  · obtain ⟨v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,start,_,_,fleet,_⟩ := prior
    obtain ⟨l,z,i,eq',dis',_,ext,_⟩ := wires.erase_ticket s eq dis start p big live arg run
    have same_ : k=l := (Finmap.union_cancel away dis').mp (heap.symm.trans eq')
    subst l
    intro i hi
    exact (stable_ i hi).trans (ext.outside i (fleet.joint.live hi)
      (fun hit => fleet.away i (.inr (.inr (.inl hit))) hi)
      (fun hit => fleet.away i (.inr (.inr (.inr hit))) hi)).1

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
