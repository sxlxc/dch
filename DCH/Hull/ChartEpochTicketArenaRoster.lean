module

public import DCH.Hull.ChartEpochTicketArenaFinish
public import DCH.Hull.ChartEpochTicketArenaWalk
import Mathlib.Tactic

/-! Project the roster and the flag tree out of a represented mixed-history chart. -/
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

namespace Tracked
open ArenaChart
variable {caller : Rows 8} {source dest : Memory8}


def pointsReg : Fin total := Fin.castAdd 24 (ChartIndex.persistent 26 wires.header.points)

theorem roster (ok : StampedChart hs j (work u) frame past a cap fee) :
    Entries u.heap (u.reg pointsReg) a.data.scan.ret := by
  cases ok with
  | initial cold eq clear =>
    exact cold.empty wires.header.points wires.distinct.level.2.1.symm
  | @live a rows c f A eq apart active pair =>
    obtain ⟨scope,v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,entry,_⟩ := active.stored
    change u.heap=rows ∪ frame at eq
    have inside : Roster.Includes rows u.heap := by
      rw [eq]
      exact fun i hi => Finmap.lookup_union_left hi
    rw [←v.scan,show u.reg pointsReg=Arena.front v.live .nil from entry.mounted.first]
    exact Roster.appendable entry.mounted.roster.entries inside

theorem sources (ok : Restoration.Ready u frame past a cap fee R n) :
    ∃xs m,Roster.Guide u.heap (u.reg (mount 0)) xs m ∧ m≤n ∧
      Entries u.heap (u.reg pointsReg) a.data.scan.ret ∧ (xs++a.data.scan.ret).Nodup ∧
      (xs++a.data.scan.ret).toFinset=a.data.live ∪ R := by
  obtain ⟨pending,h,dis,chart,flags⟩ := ok
  obtain ⟨xs,m,guide,lim,unique,eq⟩ := ArenaChart.Roster.ready flags
  obtain ⟨base,heap,_⟩ := isolate chart dis
  change u.heap=h ∪ base at heap
  have inside : Roster.Includes h u.heap := by
    rw [heap]
    exact fun i hi => Finmap.lookup_union_left hi
  obtain ⟨once,live_,_⟩ := a.data.scan_ok
  refine ⟨xs,m,guide.more inside,lim,roster chart,?_,?_⟩
  · refine List.nodup_append.mpr ⟨unique,once,?_⟩
    intro p hp q hq same
    subst q
    have seen : p∈R := eq ▸ List.mem_toFinset.mpr hp
    exact (pending_iff.mp (pending seen)).1 (live_ ▸ List.mem_toFinset.mpr hq)
  rw [List.toFinset_append,eq,live_,Finset.union_comm]

def move := Assignment.copy pointsReg (mount 1)
def readRoster : Code := .seq 0 (move.routine 6)
  (RegisterMap.program (ArenaChart.Roster.collect.bank 12) mount)

theorem readRoster_runs (ok : Restoration.Ready u frame past a cap fee R n) :
    ∃v xs,readRoster.Runs u v (76*n+17) (u.size+4*n) ∧
      Entries v.heap (v.reg (mount 1)) xs ∧ xs.Nodup ∧ xs.toFinset=a.data.live ∪ R := by
  let z := u.put (mount 1) (u.reg pointsReg)
  let start : ArenaChart.Roster.Mem := (dict z).base (K:=12)
  obtain ⟨xs,m,guide,lim,es,once,eq⟩ := sources ok
  have head_ : start.reg 0=u.reg (mount 0) := Function.update_of_ne
    (mount.injective.ne (by decide : (0 : Fin 24)≠1)) ..
  have roster_ : start.reg 1=u.reg pointsReg := Function.update_self ..
  have tree : ArenaChart.Roster.Guide start.heap (start.reg 0) xs m := head_.symm ▸ guide
  have chain : Entries start.heap (start.reg 1) a.data.scan.ret := roster_.symm ▸ es
  obtain ⟨t,run,out⟩ := ArenaChart.Roster.collect_runs start tree chain
  have large := ArenaChart.Roster.collect.bank_runs (Store.extra (R:=12) (K:=12) (dict z)) run
  unfold start at large
  rw [Store.extend_base] at large
  obtain ⟨v,go,_,project⟩ := mounted large
  have pre : (move.routine 6).Runs u z 1 u.size :=
    Assignment.runs (a:=move) (s:=u) rfl
  have size : (Store.base (R:=12) (K:=12) (dict z)).size=u.size := rfl
  refine ⟨v,xs++a.data.scan.ret,(Routine.seq_runs 0 pre go).mono (by omega) (by omega),
    ?_,once,eq⟩
  change Entries (dict v).heap ((dict v).reg 1) _
  rw [project]
  exact out

def harvest := Arena.program readRoster

/-- Enumerate the live roster, including all revived pending keys. The resulting
arena still owns its traversal stack and can be reclaimed in one sweep. -/
theorem Ready.harvest (old : Ready source caller past a cap fee R n) :
    ∃t xs,Tracked.harvest.Runs source t (18*(76*n+17)) (source.size+4*n) ∧
      Listed t caller ∧ Entries (logical t).heap ((logical t).reg (mount 1)) xs ∧
      xs.Nodup ∧ xs.toFinset=a.data.live ∪ R ∧
      18*(76*n+17)+payment t caller≤payment source caller+(18*76+16)*n+18*17 := by
  obtain ⟨v,xs,go,out,once,eq⟩ := readRoster_runs old.2
  rw [logical_size] at go
  obtain ⟨t,run,view,spine⟩ := old.1.edit go
  refine ⟨t,xs,run,spine,by rw [view];exact out,once,eq,?_⟩
  have size := run.output_size
  unfold payment
  omega

end Tracked
end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
