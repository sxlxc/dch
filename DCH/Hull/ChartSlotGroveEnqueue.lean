module

public import DCH.Hull.ChartSlotGroveRepoint
import Mathlib.Tactic

/-! Execute the publication and erase commands' writer on the repaired root and the previously saved retirement list. Include all rows of the two commands and the publication payload. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}

namespace Owner
open IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
variable {c : Config} {p : Point} {v : Tagged hs hp j} {s : Desk}
  {g : Point → ℕ} {book next after : Rows 6} {slot : Word} {ps : List Point}

open IntervalTree.BucketMemory.Native.Historical (Preserves)
open JoinDelete (inputsAt)
open SingletonEdit

namespace Solo

variable {fb : Fallback} {archive : Rows 6} {t : Desk} {big : 256≤j} {live : p∈v.data.live}
  {J K : Rows 9} {l r child leaf_ root : ℕ} {side : Bool}
  {S T : Finset Point} {A B : List Merger.Physical.Cell} {fork : Wire.Mounted J H d S T A B l r child leaf_ root}

variable {T₀ : Rows 9} {at_ : At v p live db m fork side}
  {z : Rows 6} {nextMate : ℕ → ℕ}
open Buckets.Packet (LineStack)


open Grove Upward
variable {node n work : ℕ} {x : Merger.Physical.Cell} {trees : List (Finset Point)}
  {u : Desk} {k b : Rows 6} {afterMate : ℕ → ℕ}

def requeue : Code37 := .seq 0 repoint publish

structure Enqueued (v : Tagged hs hp j) (p : Point) (big : 256≤j) (live : p∈v.data.live)
    (c : Config) (d : JoinDelete.Physical.Directory) (db : Slot.Table (epochHeight j))
    (K : Rows 9) (nextMate : ℕ → ℕ) (fb : Fallback) (node : ℕ)
    (g : Point → ℕ) (book next frame z k : Rows 6) (t u : Desk) : Prop where
  ready : Descent.Ready u K nextMate k (next ∪ frame)
  apart : next.Disjoint frame
  kept : Preserves z k
  planted : PlacedReport d K node (removedLines v p live) p g (.ptr (db.addr (Slot.target v p live))) book next
  queued : ReadyQueue c (fixedRows K k nextMate) fb (u.reg 19) (Journal.emitErase v p big live).journal.ret
  pins : Saved (ports t) (ports u)
  top : u.reg 35=t.reg 35
  bot : u.reg 36=t.reg 36

set_option maxRecDepth 4096 in
theorem requeue_runs {evidence : Prop}
    (route : RoutedTree v p big live c d db ids m b w H mate fb g book frame s evidence)
    (receipt : Cleanup.Arrival m d p H node (removedLines v p live) s t K)
    (ready : Descent.Ready t K nextMate z (book ∪ frame)) (kept : Kept H w mate K z nextMate)
    (dir : Directory c g book frame (v.erase p big live).ret.data.live)
    (tag : c.tag=v.book.tag) (small : Short v p live) :
    let r := (packet (removedLines v p live) p).length
    let a := (changed v p big live).length
    ∃u next k,requeue.Runs t u (22*r+48*(j+1)+189*a+148) (t.size+5*a+2) ∧
      Enqueued v p big live c d db K nextMate fb node g book next frame z k t u := by
  obtain ⟨a,next,walk,mid,sep,planted,hands,root,_⟩ := repoint_runs route receipt ready kept dir
  have saved : Hands s a := fun i hi => (hands i hi).trans (receipt.saved i hi)
  obtain ⟨h,fixed,cuts⟩ := route.ready.cuts
  have ends : Bookends c (fixedRows K z nextMate) fb a :=
    cuts.reuse (fixed.kept ⟨kept.spare⟩).fixed (saved 35 (by decide)) (saved 36 (by decide))
  obtain ⟨r,stored,occupied⟩ := route.ready.ranks
  have level : Header.Level (a.reg 5) j := by
    rw [saved 5 (by decide),←show r.reg 5=s.reg 5 from congrFun stored 0]
    exact occupied.state.ready.level
  have src := return_source receipt route.ready kept ready big
  rw [←root] at src
  obtain ⟨u,w,build_,heap,away,ext,release,hold,line,stack,issued⟩ :=
    build_runs a big level mid.heap mid.dis mid.release (packed_live mid.packed_) ends src (upperChain_increasing _)
  have old := Writer.stack_more route.saved (protected_stack kept)
  rw [←saved 34 (by decide),←stack] at old
  have live_ : packedRows K nextMate ⊆ w.keys := by
    intro i hi
    obtain ⟨row,read⟩ := Finmap.mem_iff.mp (packed_live mid.packed_ hi)
    exact Finmap.mem_of_lookup_eq_some (ext _ _ read)
  have arg := (line.trans (saved 33 (by decide))).trans route.input
  obtain ⟨last,k,send_,done_,dis,more,release_,regs,top,bot,payload⟩ :=
    send_runs u hold heap away release arg (route.ready.points _ live).active live_
      (Writer.stack_more old (Writer.restrict _ ext)) issued
  have keep := Writer.preserve ext more
  have both := Routine.seq_runs 0 walk (Routine.seq_runs 0 build_ send_)
  have packed_ : Packed K k nextMate := mid.packed_.move fun i hi => by
    obtain ⟨row,read⟩ := Finmap.mem_iff.mp hi
    exact (keep _ _ read).trans read.symm
  refine ⟨last,next,k,both.mono (by omega) ?_,⟨done_,dis,packed_,release_⟩,sep,keep,planted,?_,
    ⟨regs.level.trans (hands 5 (by decide)),regs.root.trans (hands 10 (by decide)),
      regs.lo.trans (hands 12 (by decide)),regs.hi.trans (hands 13 (by decide)),
      regs.release.trans (hands 14 (by decide))⟩,
    top.trans (hands 35 (by decide)),bot.trans (hands 36 (by decide))⟩
  · have prev := walk.output_size
    have bound := build_.output_size
    omega
  · rw [short_journal v p big live route.path.seen small,←tag]
    exact payload

end Solo

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
