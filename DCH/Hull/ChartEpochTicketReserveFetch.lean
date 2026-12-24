module

public import DCH.Hull.ChartEpochTicketReserveCollect
import Mathlib.Tactic

/-! Read the next point and its successor in three physical instructions. -/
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
open Slot.Primary.Lift hiding Host logical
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


open Slot.Primary.Grove (packet)
open Slot.Primary.Grove.Upward (reports prepaid)
open JoinDelete.ReplyPath (remaining)

open Slot.Primary.Grove (original Archived Postponed tombstones)
open Parametric.Outer Kinetic.Tournament
open TicketTree (Wide)
open TicketTree.Flags (Status flags)
open Merger.Physical.BridgeCode (Script Atom assign load)
namespace Restoration
variable {past : Archived rep j} {R : Finset Point} {ps : List Point}
variable {u v z : Machine} {status : Point → Status} {w : Word}

open LowHistory (Request issued)
open Mixed.Forest.Session (Action updates)
open IntervalTree.BTree.Addressed.DirectoryMachine (Ratio)
variable {actions : List Action} {time peak count : ℕ}




namespace LocalArena
open ArenaChart
open PointerMachine.Reserve (Sealed high entryState)
variable {foreign outside : Finset ℕ} {x y : Tracked.Memory8}

variable {caller new_ region : Rows 10} {home dest base₀ : Home}

namespace Replay
set_option maxRecDepth 6000

abbrev width := arity+4
abbrev Reg := Fin (width+4)
abbrev Mem := PointerMachine.Store (width+4) 10
abbrev Program := Routine (width+4) 10
abbrev Steps := Script (width+4) 10
abbrev Extra := Fin 4 → Word
def pos (i : Fin 4) : Reg := Fin.natAdd width i
def base_ (i : Fin width) : Reg := Fin.castAdd 4 i
abbrev slot (i : Fin total) := base_ (Arena.port (Arena.port i))

def stream (old cur : Word) : Extra := ![old,cur,.nil,.nil]
def closed (old : Word) : Extra := ![old,.nil,.nil,.scalar 1]

def fetch : Steps := Merger.Physical.BridgeCode.ops
  [.read (pos 1) 0 (slot 1),.read (pos 1) 1 (slot 2),.read (pos 1) 2 (pos 1)]
def restoreOne : Program := .seq 0 (fetch.code 0) ((kernel.edit false).bank 4)
def stop : Program := (Assignment.constant 1 (pos 3)).routine 10
def body : Program := .branch (.equal (pos 1) (pos 2)) stop restoreOne
def restore : Program := .repeatWhile (.equal (pos 2) (pos 3)) 0 body
variable {head_ cur : Word}

theorem put (s : Home) (z : Extra) (i : Fin width) (v : Word) :
    (s.extend z).put (base_ i) v=(s.put i v).extend z := by
  simp only [base_,Store.put,Store.extend,PointerMachine.Store.mk.injEq,and_true]
  unfold width at *
  funext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · by_cases eq : k=i
    · subst k;simp
    simp [Function.update_of_ne eq,Function.update_of_ne (fun h => eq (Fin.castAdd_inj.mp h))]
  have ne : Fin.natAdd (arity+4) k≠Fin.castAdd 4 i := by
    intro h
    have := congrArg Fin.val h
    simp at this;omega
  simp [Function.update_of_ne ne]

theorem save (s : Home) (z : Extra) (i : Fin 4) (v : Word) :
    (s.extend z).put (pos i) v=s.extend (Function.update z i v) := by
  simp only [pos,Store.put,Store.extend,PointerMachine.Store.mk.injEq,and_true]
  unfold width at *
  funext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · have ne : Fin.castAdd 4 k≠Fin.natAdd (arity+4) i := by
      intro h
      have := congrArg Fin.val h
      simp at this;omega
    simp [Function.update_of_ne ne]
  by_cases eq : k=i
  · subst k;simp
  have ne : Fin.natAdd (arity+4) k≠Fin.natAdd (arity+4) i := fun h =>
    eq (Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))
  simp [Function.update_of_ne eq,Function.update_of_ne ne]

theorem load_slot (s : Home) (z : Extra) (i : Fin 4) :
    (s.extend z).reg (pos i)=z i := by simp [pos,Store.extend]

theorem fetch_runs (head_ : Word) (old : ∀i∈caller,home.heap.lookup i=caller.lookup i)
    (step : Entries (Arena.project (Arena.project caller)) cur (p::ps)) :
    ∃tail,fetch.exec (home.extend (stream head_ cur))=
      some ((input home p).extend (stream head_ tail)) ∧
      Entries (Arena.project (Arena.project caller)) tail ps ∧ cur≠.nil := by
  obtain ⟨i,r,rfl,rd,x,y,next⟩ := step
  rw [Arena.project_lookup] at rd
  obtain ⟨inner,rd',rfl⟩ := Option.map_eq_some_iff.mp rd
  rw [Arena.project_lookup] at rd'
  obtain ⟨row,hit,rfl⟩ := Option.map_eq_some_iff.mp rd'
  have read := (old i (Finmap.mem_of_lookup_eq_some hit)).trans hit
  change row 0=.scalar p.1 at x
  change row 1=.scalar p.2 at y
  have upd : Function.update (stream head_ (.ptr i)) 1 (row 2)=stream head_ (row 2) := by
    funext i;fin_cases i <;> rfl
  refine ⟨row 2,?_,next,by simp⟩
  have heap (u : Home) (z : Extra) : (u.extend z).heap=u.heap := rfl
  have ph (s : Home) (i : Fin width) (w : Word) : (s.put i w).heap=s.heap := rfl
  have ptr (s : Home) : (s.extend (stream head_ (.ptr i))).reg (pos 1)=.ptr i :=
    load_slot ..
  simp [fetch,Merger.Physical.BridgeCode.ops,Script.exec,Atom.exec,ptr,heap,ph,read,x,y,
    slot,put,save,upd,input]


end Replay

end LocalArena


end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
