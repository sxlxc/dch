module

public import DCH.Hull.ChartEpochTicketSingleton
import Mathlib.Tactic

/-! The two sentinel lookups on the first page preserve the represented keys. No transfer is charged to a newly admitted point. -/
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

open Buckets
open Buckets.Seek.Up (initialRoot initialCached)

theorem PairedRoot.of_first {x : Point}
    (tree : idx.tree=First.target emptyIndex (singletonReport x)) : PairedRoot idx :=
  ⟨x,by rw [tree]; rfl,by rw [tree]; exact initialCached _ _⟩

theorem PairedRoot.insertion (paired : PairedRoot idx) (c : Config) (p : Point) :
    Stream.inserted c idx [singletonReport p]=Buckets.Renew.next idx := by
  obtain ⟨k,t,root,cache,all_⟩ := (paired.found c p).resolve_left (by simp)
  exact (next_eq root cache all_).1

theorem PairedRoot.after (paired : PairedRoot idx) (old : Prepared a idx cs s h c f B)
    (last : a.data.idx=(one a idx (.publish [] [singletonReport p])).ret.data) :
    PairedRoot a.data.idx := by
  have names := old.registry.naming
  have tree : a.data.idx.tree=(Buckets.Renew.next idx).tree := by
    rw [last,←JournalAdapter.project a names.2.1 names.1 names.2.2,
      ←Stream.actual_eq,Payload.tree,paired.insertion]
  obtain ⟨x,root,cache⟩ := paired
  exact ⟨x,by rw [tree];exact root,by rw [tree];exact cache⟩

theorem hit_allowance {ticket : Point→ℕ} (paired : PairedRoot idx)
    (absent : idx.db.links.actual.owner (ticket p)=none) (c : Config) (M : ℕ) :
    allowance M c idx [] ticket [singletonReport p]=Stream.cost M c.exponent 1 1 0 := by
  let r := singletonReport p
  let m := Stream.inserted c idx [r]
  have nil_ : m.db.links.actual.owner (ticket p)=none := by
    unfold m r
    rw [paired.insertion]
    exact absent
  have clear (d) : Batch.failures c m [(ticket p,d)]=[] := by
    have never (x) : Write.failure (Buckets.effect c m (ticket p) x)=false := by
      cases x <;> simp [Buckets.effect,Write.failure,nil_,Buckets.decideChange]
    simp [Batch.failures,Write.forced,never]
  have no : Batch.failures c m (Stream.schedule c m ticket [r])=[] := by
    simp only [Stream.schedule,List.flatMap_cons,List.flatMap_nil,List.append_nil,Packet.chunkEdits]
    cases Buckets.Locate.destination c m r.lo r.hi with
    | none => rfl
    | some u => exact clear _
  change Stream.cost M c.exponent 1 1 (Batch.failures c m (Stream.schedule c m ticket [r])).length=_
  rw [no];rfl

theorem single_resident (a : State hs baseHeap j) (p : Point) (big : 256≤j) (room fresh)
    (paired : PairedRoot a.data.idx)
    (journal : (emitAdd a p big room fresh).journal.ret=[.publish [] [singletonReport p]])
    (old : Prepared (a.add p big room fresh).ret a.data.idx [.publish [] [singletonReport p]] s h c f B) :
    let b := (a.add p big room fresh).ret
    Resident b c a.data.idx [.publish [] [singletonReport p]] (Stream.cost navTime j 1 1 0) 1 := by
  let b := (a.add p big room fresh).ret
  let book := (a.book.intern p).ret
  have free := owners_free (a.data.rebase (a.book.intern_ok p).1) p fresh
    (book.named (a.book.intern_ok p).2.1).2
  have history := add_entry (pre:=[]) (ids:=[]) (rs:=[singletonReport p]) (tail:=[]) a p big room fresh journal
  have price := hit_allowance (ticket:=b.book.tag) (p:=p) paired free.2 c navTime
  rw [old.registry.naming.2.2] at price
  rw [←price]
  have ok := Resident.cons (a:=b) history (paired.found c p) (.nil _)
  exact ok

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
