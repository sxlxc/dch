module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowPromoteTicket
import Mathlib.Tactic

/-! Initialize and update the buffered chart with persistent labels, retaining the protected source rows. -/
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


open Slot.Primary.Grove (original)
variable {target : Archived rep j}

set_option maxRecDepth 4096 in
theorem begin_window_seed (hs : Merger.Spec ops rep φ C) (cold : Cold s j)
    (p : Point) (big : 256≤j) (arg : Argument s p)
    (room fresh) (promote : ArchiveStep (startState hs j) p big room fresh
      (original (startState hs j)) target) :
      let a := startState hs j
      let b := (a.add p big room fresh).ret
      let plan := emitAdd a p big room fresh
      ∃r after d fb,(handoff wires.add bank.insertWindow).Runs s r
        ((Epoch.Registry.rate+2169)*(j+1)+80119*plan.primary+1722) (s.size+334*plan.primary+38) ∧
        r.heap=after ∪ s.heap ∧ after.Disjoint s.heap ∧
        Prepared b emptyIndex plan.journal.ret r after d Bank.firstFleet (initialRows fb) ∧
        Buffered bank b emptyIndex plan.journal.ret ⟨r.extra,after⟩ d Bank.firstFleet {} (Stamped b target) ∧
        LocalIndex d after Bank.firstFleet emptyIndex (r.extra (operand 105 2)) (initialRows fb) ∧
        d.pages=∅ ∧ d.root=.nil ∧ r.extra (operand 105 2)=.nil ∧ d.space after Bank.firstFleet≤334*plan.primary+38 ∧
        d.potential Bank.firstFleet emptyIndex=0 := by
  have prior : bank.Staged (startState hs j) ⟨s.extra,∅⟩ (Bank.blank j) Bank.firstFleet none {}
      (Stamped (startState hs j) (original (startState hs j))) := by
    obtain ⟨v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,entry,layout,fixed,held⟩ :=
      bank.equipped_empty hs baseHeap j s.extra cold.level cold.empty
    refine ⟨v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,entry,layout,fixed,held,
      ⟨⟨⟨Slot.Primary.Grove.Postponed.start _,?_⟩,?_⟩,?_⟩⟩ <;>
      exact fun _ hi => (List.not_mem_nil hi).elim
  have eq : s.heap=(∅ : Rows 6) ∪ s.heap := by simp
  obtain ⟨r,after,d,go,heap,sep,image,update,kept⟩ := prior.add_window eq
    (by intro i hi;obtain ⟨v,rd⟩ := Finmap.mem_iff.mp hi;simp at rd) p big room fresh arg promote
  have root : d.root=.nil := update.root
  have pages : d.pages=∅ := update.pages
  obtain ⟨fb,current,valid⟩ := fallback image.original.forget
  have index := first_index current valid pages root
  have nil_ (i : Fin 7) : r.extra (operand 105 i)=.nil :=
    (protected_operands kept i).trans (cold.empty _ (JournalAdapter.separated i (Fin.natAdd 39 (5 : Fin 66))))
  rw [←nil_ 2] at index
  refine ⟨r,after,d,fb,go,heap,sep,index.prepare current ((nil_ 1).trans root.symm),
    image,index,pages,root,nil_ 2,?_,(same_potential update _).trans (empty_cost j)⟩
  rw [first_space current pages]
  apply first_room heap sep
  rw [←Nat.add_assoc s.heap.keys.card _ 38]
  exact go.output_size



set_option maxRecDepth 4096 in
theorem Stored.begin_window_advance
    (stored : Stored a s own rest frame c f A q fb (Stamped a past))
    (p : Point) (big room fresh) (arg : Argument s p)
    (carry : ArchiveStep a p big room fresh past target) :
    let b := (a.add p big room fresh).ret
    let plan := emitAdd a p big room fresh
    ∃r after d B,(handoff wires.add bank.insertWindow).Runs s r
      ((Epoch.Registry.rate+2169)*(j+1)+80119*plan.primary+1722) (s.size+334*plan.primary+38) ∧
      r.heap=after ∪ frame ∧ after.Disjoint frame ∧
      Buffer b a.data.idx plan.journal.ret r after d f A B own q fb (Stamped b target) ∧
      Admission c d f (own ∪ rest) after ∧ KeptLines c d ∧ SameKeys c d a.data.idx ∧
      (∀i,r.extra (operand 105 i)=s.extra (operand 105 i)) ∧
      r.extra (degreeLane 105)=s.extra (degreeLane 105) := by
  have eq : s.heap=(own ∪ rest) ∪ frame := by rw [Finmap.union_assoc];exact stored.heap
  have dis : (own ∪ rest).Disjoint frame := (Finmap.disjoint_union_left ..).mpr
    ⟨((Finmap.disjoint_union_right ..).mp stored.dis).2,stored.ext⟩
  obtain ⟨scope,prior⟩ := stored.housed
  obtain ⟨t,src,qrows,issue,read_,pres,arrived,free,unchanged,v,addr,td,dir,table,ids,
    x,w,H,mate,r,book,g,i,post,hit,coord,old,safe,fleet,protect,marked,input⟩ :=
    prior.issue_private eq dis p big room fresh arg
  obtain ⟨u,b,full,k,z,M,mate',d',e,js,held,next,inner_,owner,run,advanced,out,queue,_,spare,_,_,same,change,
    ext,cells,start,_,_,heap,split_,apart',flags,labels⟩ :=
    registeredWindow_runs a p big room fresh carry marked.1.1.1 marked.1.1.2 marked.1.2 old.ranks input
  have away := (post.indexed.locate hit).2
  obtain ⟨after,cut,contacts,stable⟩ := safe.complete (h:=(bank.gather src).heap)
    arrived free (area post) hit away coord old.contacts same change ext cells start heap split_ apart'
  let y := (a.add p big room fresh).ret
  have part : Buckets.Lines.Restored (withBook b y.book) after full.heap frame z next td v.live :=
    ⟨cut.split,cut.apart,cut.read,cut.away,cut.tickets⟩
  obtain ⟨trim,apart⟩ := out.trim (bank.save_retained src full after) part
  have track := bank.track post stable (level_of_layout out.layout)
  obtain ⟨now,rows⟩ := fleet.promote safe hit arrived free old.ranks.stored old.ranks.names.decode
    change ext start heap split_ apart' cut.split trim.stored trim.cells trim.off apart
  have retained := protect.promote safe hit arrived free change ext start heap split_ apart' cut.split spare y.book
  have extra := retained.borrow trim.read trim.apart apart now.away
  have returned := (Buckets.Lines.return_heap change ext start heap split_ apart'
    (safe.away (.inl (Finset.mem_union_left _ hit))).1).1
  have shared := shared_after stored.small marked.2 protect fleet arrived returned
  let fallback := ensureRow (withBook b y.book) p r
  have actual : ReadyQueue (withBook b y.book) (fixedRows M z mate') fallback
      ((bank.save src full).extra (bank.saved 19)) (emitAdd a p big room fresh).journal.ret := by
    rw [bank.save_private _ (by decide) (by decide) (by decide)]
    exact ReadyQueue.of_ready queue
  have readable := actual.more (Buckets.PairPage.mask_keep z (packedRows M mate'))
  have code := Routine.seq_runs (port 0) issue (Routine.seq_runs (port 0) read_ (bank.store_window run))
  have top := issue.output_size
  have sett : (bank.gather src).size≤t.size := read_.output_size
  have copied : ∀i,(∀l,bank.saved l≠i) → wires.Outside i →
      i≠wires.header.live → i≠wires.header.points → i≠wires.header.arena →
      (bank.save src full).extra i=s.extra i :=
    fun i off tree live points arena => (bank.save_kept i off).trans (pres i tree live points arena)
  have identity : fallback=fb := Option.some.inj (retained.cut fb stored.cut)
  refine ⟨bank.save src full,after,withBook b y.book,borrowed A (fixedRows M z mate') fallback,
    code.mono ?_ (by omega),cut.split,cut.apart,
    ⟨older_kept retained extra,congrArg some identity,
      ⟨now.joint,now.align,now.valid,now.distinct,v,addr,td,d',e,js,k,z,M,mate',fallback,next,
        owner,track,trim,apart,contacts,now.away,extra,⟨⟨⟨advanced,flags⟩,labels⟩,shared⟩,readable⟩,?_⟩,
    (admission change rows).before unchanged,change.old,
    SameKeys.intern a p old.ranks.tag trim.tag,protected_operands copied,protected_degree copied⟩
  · rw [Nat.add_mul];omega
  · rw [←identity]
    exact actual.more (packet_kept shared)

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
