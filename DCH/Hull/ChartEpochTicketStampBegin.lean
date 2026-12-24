module

public import DCH.Hull.ChartEpochTicketStampChart
public import DCH.Hull.ChartEpochTicketStampInsert
import Mathlib.Tactic

/-! Set the owner flag for both the first insertion and subsequent insertions into a current forest. -/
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


open Slot.Primary.Grove (Archived original)
variable {past target : Archived rep j}

set_option maxRecDepth 4096 in
theorem Stamped.begin_add (mark : Stamped a s h c f A past)
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame) (p : Point)
    (big : 256≤j) (room : a.data.count+1≤2^(j+1)) (fresh : p∉a.data.live) (arg : Argument s p)
    (promote : ArchiveStep a p big room fresh past target) :
    let b := (a.add p big room fresh).ret
    let plan := emitAdd a p big room fresh
    ∃r after d,(handoff wires.add bank.insertStamped).Runs s r
      ((Epoch.Registry.rate+2169)*(j+1)+80075*plan.primary+1606) (s.size+334*plan.primary+38) ∧
      r.heap=after ∪ frame ∧ after.Disjoint frame ∧
      Prepared b a.data.idx plan.journal.ret r after d f A ∧
      Buffered bank b a.data.idx plan.journal.ret ⟨r.extra,after⟩ d f A (StoredMarks b target) ∧
      LocalIndex d after f a.data.idx (r.extra (operand 105 2)) A ∧
      d.space after f≤c.space h f+334*plan.primary+38 ∧
      d.potential f a.data.idx=c.potential f a.data.idx := by
  have old := mark.serving
  obtain ⟨scope,prior⟩ := mark.stored
  obtain ⟨r,after,d,go,heap,sep,command,update,kept⟩ := prior.add_stamped eq dis p big room fresh arg promote
  have image := command.original.forget
  have tag : c.tag=a.book.tag := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,layout,_⟩ := prior
    exact layout.ranks.tag
  have keys := SameKeys.intern (d:=d) a p tag image.naming.1
  have index := old.index.admitLine old.read keys update image
  rw [←protected_operands kept 2] at index
  have root := (protected_operands kept 1).trans (old.root.trans update.root.symm)
  refine ⟨r,after,d,go,heap,sep,index.prepare image root,command,index,?_,same_potential update _⟩
  rw [Nat.add_assoc]
  apply old.register_space update eq heap sep image
  rw [←Nat.add_assoc s.size _ 38]
  exact go.output_size

set_option maxRecDepth 4096 in
theorem Cold.begin_stamped (hs : Merger.Spec ops rep φ C) (cold : Cold s j)
    (p : Point) (big : 256≤j) (arg : Argument s p)
    (room fresh) (promote : ArchiveStep (startState hs j) p big room fresh
      (original (startState hs j)) target) :
      let a := startState hs j
      let b := (a.add p big room fresh).ret
      let plan := emitAdd a p big room fresh
      ∃r after d fb,(handoff wires.add bank.insertStamped).Runs s r
        ((Epoch.Registry.rate+2169)*(j+1)+80075*plan.primary+1606) (s.size+334*plan.primary+38) ∧
        r.heap=after ∪ s.heap ∧ after.Disjoint s.heap ∧
        Prepared b emptyIndex plan.journal.ret r after d Bank.firstFleet (initialRows fb) ∧
        Buffered bank b emptyIndex plan.journal.ret ⟨r.extra,after⟩ d Bank.firstFleet {} (StoredMarks b target) ∧
        LocalIndex d after Bank.firstFleet emptyIndex (r.extra (operand 105 2)) (initialRows fb) ∧
        d.pages=∅ ∧ d.root=.nil ∧ r.extra (operand 105 2)=.nil ∧ d.space after Bank.firstFleet≤334*plan.primary+38 ∧
        d.potential Bank.firstFleet emptyIndex=0 := by
  have prior : bank.Staged (startState hs j) ⟨s.extra,∅⟩ (Bank.blank j) Bank.firstFleet none {}
      (StoredMarks (startState hs j) (original (startState hs j))) := by
    obtain ⟨v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,entry,layout,fixed,held⟩ :=
      bank.equipped_empty hs baseHeap j s.extra cold.level cold.empty
    refine ⟨v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,entry,layout,fixed,held,
      ⟨Slot.Primary.Grove.Postponed.start _,?_⟩,?_⟩ <;>
      exact fun _ hi => (List.not_mem_nil hi).elim
  have eq : s.heap=(∅ : Rows 6) ∪ s.heap := by simp
  obtain ⟨r,after,d,go,heap,sep,image,update,kept⟩ := prior.add_stamped eq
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


end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
