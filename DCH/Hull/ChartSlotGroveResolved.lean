module

public import DCH.Hull.ChartSlotGroveUpper
import Mathlib.Tactic

/-! Both private Replace calls in one fixed program, with aggregate work, exact growth, a sibling receipt and a common outside frame. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


open Wire (pair Mounted)
open Merger.Physical.SharedHandle.Alignment (locate)
open Merger.Physical (Cell)
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ}


namespace Prepare
open JoinDelete.Physical.ForkPath (Packet)
open Merger.Physical (head Chain)
open JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Trim (Receipt)

variable {v : Layer hs ranks d p H} {s t u : Store 16 9} {skipped : List Point} {loc : Point → ℕ}

open SingletonEdit.Upper (side)
open JoinDelete.Physical.ReplyCopy (Passed)
variable {b : Store 16 9} {name : Point → ℕ}

local notation "report_" => (packet v.lines p)
local notation "input_" => (packet v.chosen.lines p)

def resolve : Routine 16 9 := .seq 0 call (.seq 0 (routing.code 0) call)

def work (v : Layer hs ranks d p H) (skipped : List Point) :=
  cost v.before (packet v.chosen.lines p) (packet v.lines p) skipped + 12 +
    cost (side v.lines) (packet v.lines p) (packet v.lines p) []

def volume (v : Layer hs ranks d p H) :=
  2*(packet v.chosen.lines p).length+4*(packet v.lines p).length

structure Resolved (v : Layer hs ranks d p H) (w : Word) (s u : Store 16 9)
    (skipped : List Point) : Prop where
  old : Dormant v s.heap w
  path : Receipt v.before v.side p (packet v.chosen.lines p) skipped
  size : u.size=s.size+volume v
  results : ∃t b loc name,Lower v s t skipped loc ∧ b.heap=t.heap ∧
    Upper v b u name ∧ Carry v w (t.reg 0) u

theorem resolve_runs (pending : Dormant v s.heap w)
    (passed : Passed s v.y.addr v.x.addr v.child w (head v.pair.fork.lower))
    (pkt : Packet d s.heap input_ (s.reg 1)) :
    ∃skipped u,resolve.Runs s u (work v skipped) (s.size+volume v) ∧ Resolved v w s u skipped := by
  obtain ⟨skip,t,loc,first,low⟩ := lower_runs pending passed.occurrence passed.thread pkt
  obtain ⟨b,send,heap,carry,slot,arg,front⟩ := routing_runs pending low passed
  obtain ⟨u,name,second,high⟩ := upper_runs pending low heap slot arg front
  have sz : b.size=t.size := congrArg (fun h : Rows 9 => h.keys.card) heap
  have left := low.size
  rw [v.lower.2.1,v.lower.2.2.2.2] at left
  have right := high.size
  rw [(extractor v.hit).2.1,(extractor v.hit).2.2.2.2] at right
  refine ⟨skip,u,(Routine.seq_runs 0 first (Routine.seq_runs 0 send second)).mono ?_ ?_,
    pending,low.receipt,?_,t,b,loc,name,low,heap,high,carry.saved high.saved⟩
  · unfold work;omega
  · unfold volume;omega
  · unfold volume;omega

theorem Resolved.frame (res : Resolved v w s u skipped) (hi : i∈s.heap.keys)
    (off : i∉v.pair.fork.lowerCache.rows++v.pair.fork.upperCache.rows) :
    u.heap.lookup i=s.heap.lookup i := by
  obtain ⟨t,b,loc,name,low,same,high,_⟩ := res.results
  have prior : b.heap.lookup i=s.heap.lookup i := by
    rw [same]
    exact low.frame i hi (fun h => off (List.mem_append_left _ h))
  obtain ⟨r,rd⟩ := Finmap.mem_iff.mp hi
  exact (high.frame i (Finmap.mem_of_lookup_eq_some (prior.trans rd))
    (fun h => off (List.mem_append_right _ h))).trans prior

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
