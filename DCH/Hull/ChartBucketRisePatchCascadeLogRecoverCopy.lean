module

public import DCH.Hull.ChartBucketRisePatchCascadeLogRecoverScratch
import Mathlib.Tactic

/-! Push a temporary copy of one logged key in the wide editor. -/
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


open Slot.Primary
open Grove (Archived ArchivedForest)
open Grove.Cleanup (time space Bill)
variable {past : Archived rep j} {big : 256≤j} {live : p∈a.data.live}


local notation "WideStore" => JournalAdapter.InPlace.Expanded.Wide
local notation "narrow" => JournalAdapter.InPlace.Expanded.project
local notation "mapped" => JournalAdapter.InPlace.Expanded.regs 105
variable {wide : WideStore 105} {tag : Word}
open Grove.Cleanup (Log perPath)

open Merger.Physical.BridgeCode (Atom)

open Merger.Physical.BridgeCode (Script assign load)
open Parametric.Outer Kinetic.Tournament
open TicketTree.Flags (Status flags)
open Grove (original Postponed tombstones)
open JournalAdapter.InPlace.Expanded (W)
namespace Recover
variable {R T : Finset Point} {ps : List Point}
set_option maxRecDepth 6000
variable {u v z : Machine} {status : Point → Status} {w : Word}

open Slot.Primary.Grove.Cleanup (Log)
open Merger.Physical.BridgeCode renaming ops → instructions
variable {xs : List Point} {row : Fin 6 → Word}
set_option maxRecDepth 6000

@[simp] theorem scratch_ne1 (x) : scratch x ≠ 1 := by
  intro h
  have e := congrArg Fin.val h
  change 9+(width+W 105)+x.val=1 at e
  omega
@[simp] theorem scratch_ne2 (x) : scratch x ≠ 2 := by
  intro h
  have e := congrArg Fin.val h
  change 9+(width+W 105)+x.val=2 at e
  omega
@[simp] theorem scratch_ne3 (x) : scratch x ≠ 3 := by
  intro h
  have e := congrArg Fin.val h
  change 9+(width+W 105)+x.val=3 at e
  omega
@[simp] theorem one_ne (x) : 1 ≠ scratch x := (scratch_ne1 x).symm
@[simp] theorem two_ne (x) : 2 ≠ scratch x := (scratch_ne2 x).symm
@[simp] theorem three_ne (x) : 3 ≠ scratch x := (scratch_ne3 x).symm
@[simp] theorem scratch_eq {x y} : scratch x=scratch y ↔ x=y := by
  constructor
  · intro h;have := congrArg Fin.val h;simp [scratch] at this;exact Fin.ext this
  · exact congrArg _

@[simp] theorem n12 : (1 : Fin total) ≠ 2 := by decide
@[simp] theorem n13 : (1 : Fin total) ≠ 3 := by decide
@[simp] theorem n21 : (2 : Fin total) ≠ 1 := by decide
@[simp] theorem n23 : (2 : Fin total) ≠ 3 := by decide
@[simp] theorem n31 : (3 : Fin total) ≠ 1 := by decide
@[simp] theorem n32 : (3 : Fin total) ≠ 2 := by decide

def headWord (u : Machine) := u.reg (scratch 1)

def cell (p : Point) (w : Word) : Fin 6 → Word :=
  ![.scalar p.1,.scalar p.2,w,.nil,.nil,.nil]

inductive Stack (frame : Rows 6) : Rows 6 → Word → List Point → Prop where
  | nil : Stack frame frame .nil []
  | cons {h : Rows 6} {w : Word} {ps : List Point} {i : ℕ} (p : Point)
      (free : i∉h) (next : Stack frame h w ps) :
      Stack frame (h.insert i (cell p w)) (.ptr i) (p::ps)

def write : Script total 6 := instructions [.read (scratch 0) 0 1,.read (scratch 0) 1 2,
  .read (scratch 0) 2 (scratch 0),.write 3 0 1,.write 3 1 2,.write 3 2 (scratch 1),
  .assignment (.copy 3 (scratch 1))]

def duplicate : Code := .seq 0 (Arena.blankPtr (R:=depth+26+20) (F:=4) 3) (write.code 0)

def pushed (u : Machine) (p : Point) (w : Word) (i : ℕ) : Machine :=
  let regs := ((((u.put 3 (.ptr i)).put 1 (.scalar p.1)).put 2 (.scalar p.2)).put
    (scratch 0) w).put (scratch 1) (.ptr i)
  ⟨regs.reg,u.heap.insert i (cell p (headWord u))⟩

theorem pushed_saved (u : Machine) (p : Point) (w : Word) (i : ℕ) :
    Held u (pushed u p w i) := by
  apply Safe.held
  exact (((((Safe.refl u).put 3 (by decide) (.ptr i)).put 1 (by decide) (.scalar p.1)).put
    2 (by decide) (.scalar p.2)).put (scratch 0) (by simp [scratch]) w).put (scratch 1) (by simp [scratch]) (.ptr i)

set_option maxHeartbeats 800000 in
theorem duplicate_runs (ptr : cursor u=.ptr i) (rd : u.heap.lookup i=some row)
    (x : row 0=.scalar p.1) (y : row 1=.scalar p.2) :
    ∃l,l∉u.heap ∧ duplicate.Runs u (pushed u p (row 2) l) 16 (u.size+1) := by
  let l := u.heap.keys.sup Nat.succ
  let v : Machine := ⟨Function.update u.reg 3 (.ptr l),u.heap.insert l (fun _ => .nil)⟩
  have free : l∉u.heap := fun h => Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ) (Finmap.mem_keys.mpr h))
  have ne : i≠l := fun eq => free (eq ▸ Finmap.mem_of_lookup_eq_some rd)
  have fields : Function.update (Function.update (Function.update (fun _ : Fin 6 => Word.nil)
      0 (.scalar p.1)) 1 (.scalar p.2)) 2 (headWord u)=cell p (headWord u) := by
    funext a;fin_cases a <;> rfl
  unfold cursor at ptr
  have ev : write.exec v=some (pushed u p (row 2) l) := by
    unfold headWord at fields
    simp [write,instructions,Script.exec,Atom.exec,Assignment.eval,v,pushed,Store.put,ptr,rd,
      Finmap.lookup_insert_of_ne _ ne,x,y,fields,headWord]
  have first : (Arena.blankPtr (R:=depth+26+20) (F:=4) 3).Runs u v 1 (u.size+1) :=
    Arena.blankPtr_runs (R:=depth+26+20) (F:=4) u 3
  exact ⟨l,free,(Routine.seq_runs 0 first (write.sound 0 ev).1).mono
    (by decide) (max_le le_rfl first.output_size)⟩

end Recover

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
