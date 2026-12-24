module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowRestore
import Mathlib.Tactic

/-! Compose actual peer repinning, window reconstruction and queue publication without a bound on the old chain. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
open PointerMachine HeapFrame Parametric Outer Catalog Kinetic Epoch.Group Group.Native IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
open IntervalTree.BucketMemory.Native.Historical (Preserves)
open scoped Classical
namespace Marker
variable {g : Point → ℕ} {ps xs ys : List Point} {p q : Point} {c : Config}
  {w frame book next after : Rows 6} {s t : Desk} {piece : Piece} {pieces_ : List Piece}
  {head_ tag : Word} {fb : Fallback} {x : Fin 6 → Word}

open Writer.Window (PatchAt CursorAt)
open Buckets.PairPage (mask)
open JoinDelete (newlyVisible)
open Buckets.Packet (LineStack)
open Kinetic.Tournament
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {D : ℕ → ℕ} {V : Type} {hp : VerticalHeap V D} {j : ℕ}
  {v : Tagged hs hp j} {live : p∈v.data.live} {big : 256≤j}
  {before after_ : List Point} {A : Finset ℕ} {origin : Desk}

open Merger.Physical.SourceSplice (nextAt Links)
variable {m : Rows 6} {loc : Point → ℕ} {H : Rows 9} {mate : ℕ → ℕ}
  {d : JoinDelete.Physical.Directory} {S : Finset Point} {root : Word}
  {cell : Merger.Physical.Cell} {cs : List Merger.Physical.Cell} {is : List ℕ}

variable {db : Slot.Table (epochHeight j)} {ids : List ℕ}
  {z k : Rows 6} {u : Desk}

open SingletonEdit Grove Upward
open Merger.Physical.SourceSplice (Thread)
open Solo (PlacedReport original_node changed after_chain return_card LinkedRoot Unmoved)
variable {nextMate : ℕ → ℕ} {node : ℕ} {K : Rows 9} {b : Rows 6}
  {X : List Merger.Physical.Cell}

variable {evidence : Prop} {ρ : Word}

def requeue : Code37 := .seq 0 Solo.repoint (.seq 0 restore publish)

structure Enqueued (v : Tagged hs hp j) (p : Point) (big : 256≤j) (live : p∈v.data.live)
    (c : Config) (d : JoinDelete.Physical.Directory) (db : Slot.Table (epochHeight j))
    (K : Rows 9) (nextMate : ℕ → ℕ) (fb : Fallback) (node : ℕ)
    (g : Point → ℕ) (book mid next frame z k : Rows 6) (t u : Desk) : Prop where
  ready : Descent.Ready u K nextMate k (next ∪ frame)
  apart : next.Disjoint frame
  kept : Preserves z k
  planted : PlacedReport d K node (removedLines v p live) p g (.ptr (db.addr (Slot.target v p live))) book mid
  edit : Change mid next (((update v p live).born.flatMap Piece.points).map g)
  labels : ∀piece∈(update v p live).born,Labelled g next piece
  queued : ReadyQueue c (fixedRows K k nextMate) fb (u.reg 19) (Journal.emitErase v p big live).journal.ret
  pins : Saved (ports t) (ports u)
  top : u.reg 35=t.reg 35
  bot : u.reg 36=t.reg 36

set_option maxRecDepth 6000 in
theorem Routed.requeue_runs
    (route : Routed v p big live c d db ids m b w H mate fb g book frame s evidence)
    (ptr : s.reg 1=.ptr node)
    (receipt : Cleanup.Arrival m d p H node (removedLines v p live) s t K)
    (ready : Descent.Ready t K nextMate z (book ∪ frame)) (kept : Kept H w mate K z nextMate)
    (dir : Directory c g book frame (v.erase p big live).ret.data.live)
    (tag : c.tag=v.book.tag) (links : LinkedRoot K node) :
    let r := (revealed v p live).length
    ∃u mid next k,requeue.Runs t u (246*r+48*(j+1)+1344*rankBudget j+244)
      (t.size+4+30*rankBudget j+5*r) ∧
      Enqueued v p big live c d db K nextMate fb node g book mid next frame z k t u := by
  obtain ⟨a,mid,walk,ready_,sep,planted,hands,root,_⟩ := route.repoint_runs receipt ready kept dir
  have saved : Hands s a := fun i hi => (hands i hi).trans (receipt.saved i hi)
  obtain ⟨h,fixed,cuts⟩ := route.ready.cuts
  have ends : Bookends c (fixedRows K z nextMate) fb a :=
    cuts.reuse (fixed.kept ⟨kept.spare⟩).fixed (saved 35 (by decide)) (saved 36 (by decide))
  obtain ⟨r,stored,occupied⟩ := route.ready.ranks
  have level : Header.Level (a.reg 5) j := by
    rw [saved 5 (by decide),←show r.reg 5=s.reg 5 from congrFun stored 0]
    exact occupied.state.ready.level
  have src := Solo.return_source receipt route.ready kept ready big
  rw [←root] at src
  have collected := route.saved.more (Solo.protected_stack kept)
  rw [←saved 34 (by decide)] at collected
  obtain ⟨l,r,patch,record⟩ := collected
  have lay := Layout.opened ready_.heap ready_.dis sep
  obtain ⟨x,back,heap,rel,hold,line,prev,stream,lo,hi,unit,count,stack⟩ :=
    restore_runs a big level lay patch ends src record
  have cursor := route.cursor ptr receipt kept dir planted links ready_.packed_ patch prev stream
  have ok : Layout mid z frame x := ⟨heap.trans lay.heap,lay.apart,lay.dis⟩
  have here := directory_keys dir (written_keys (v:=v) (live:=live) planted)
  have arg := (line.trans (saved 33 (by decide))).trans route.input
  obtain ⟨u,next,k,issued,done,ext,release,edit,labels,regs,top,bot,payload⟩ :=
    publish_runs ok hold patch here route.path.seen arg (route.ready.points _ live).active tag
      (rel.symm ▸ ready_.release) (packed_live ready_.packed_) cursor lo hi unit count stack
  have all_ := Routine.seq_runs 0 walk (Routine.seq_runs 0 back issued)
  have packed_ : Packed K k nextMate := ready_.packed_.move fun i hi => by
    obtain ⟨row,read⟩ := Finmap.mem_iff.mp hi
    exact (ext _ _ read).trans read.symm
  obtain ⟨eq,away,apart⟩ := done.assemble
  refine ⟨u,mid,next,k,all_.mono ?_ ?_,⟨eq,away,packed_,release⟩,apart,ext,planted,edit,labels,payload,
    ⟨regs.level.trans (hands 5 (by decide)),regs.root.trans (hands 10 (by decide)),
      regs.lo.trans (hands 12 (by decide)),regs.hi.trans (hands 13 (by decide)),
      regs.release.trans (hands 14 (by decide))⟩,
    top.trans (hands 35 (by decide)),bot.trans (hands 36 (by decide))⟩
  · change 22*(revealed v p live).length+25+1+_ ≤ _
    omega
  · have prev := walk.output_size
    have bound := back.output_size
    omega

end Marker
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
