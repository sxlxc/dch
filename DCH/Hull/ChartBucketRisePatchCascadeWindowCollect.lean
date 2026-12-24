module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowPrepare
public import DCH.Hull.ChartBucketRisePatchCascadeWindowRecord
import Mathlib.Tactic

/-! Collect the tagged retiring interval and preserve its metadata across the tree edit. -/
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

def Collected (v : Tagged hs hp j) (p : Point) (live : p∈v.data.live)
    (g : Point → ℕ) (book : Rows 6) (c : Config) (m : Rows 6) (w : Word) :=
  ∃l r,PatchAt (removedLines v p live) p (rankBudget j) (update v p live) l r ∧
    Writer.Window.Record c m w (priorPtr v p live g book) (l.length+r.length)
      ((update v p live).retired.flatMap Piece.points)

theorem Collected.more (r : Collected v p live g book c m head_) (ext : Preserves m k) :
    Collected v p live g book c k head_ := by
  obtain ⟨l,r,patch,rec_⟩ := r
  exact ⟨l,r,patch,rec_.more ext⟩

def stash : Note := assign (.copy 7 34)
def collect : Code37 := .seq 0 prepare (.seq 0 (Writer.Window.record.bank 21)
  (.seq 0 (stash.code 0) (returnRanks.code 0)))

set_option maxRecDepth 4096 in
theorem collect_runs (s : Desk) (ok : Lift.Layout c v d db ids s m w H mate (some fb))
    (eq : s.heap=w ∪ (book ∪ frame)) (dis : w.Disjoint (book ∪ frame))
    (apart : book.Disjoint frame) (old : Pins v db g book m H d)
    (dir : Directory c g book frame v.data.live) (marks : Marked v g book)
    (arg : s.reg 33=incidence c p) (seen : Visible v p live) :
    let n := lineCount (update v p live).retired
    ∃t k,collect.Runs s t (62*n+129) (s.size+n+1) ∧
      t.heap=k ∪ (book ∪ frame) ∧ k.Disjoint (book ∪ frame) ∧ Preserves w k ∧
      Lift.Layout c v d db ids t m k H mate (some fb) ∧
      t.reg 33=incidence c p ∧ t.reg 35=s.reg 35 ∧ t.reg 36=s.reg 36 ∧
      Collected v p live g book c (fixedRows H k mate) (t.reg 34) := by
  obtain ⟨l,r,patch⟩ := visible_patch seen
  obtain ⟨a,read_,heap,rel,stored,line,prev,res,count,src⟩ := prepare_runs s ok
    (Layout.opened eq dis apart) old dir marks arg seen patch
  obtain ⟨_,_,state⟩ := ok.ranks
  have release : Release w (a.reg 15) := rel.symm ▸ ok.ranks.release
  obtain ⟨b,k,run,room,ext,stack⟩ :=
    Writer.Window.record_runs (a.base (R:=16) (K:=21)) (frame:=book ∪ frame)
      ⟨heap.trans eq,dis,release,packed_live state.start.data.heap⟩ src count prev res
  let u : Desk := b.extend (a.extra (R:=16) (K:=21))
  let t := u.put 34 (u.reg 7)
  have saved : Shelved s t :=
    ⟨stored.level,stored.root,stored.lo,stored.hi,stored.rel,stored.top,stored.bottom⟩
  have bank := Writer.Window.record.bank_runs (a.extra (R:=16) (K:=21)) run
  rw [Store.extend_base] at bank
  have after_ : (stash.code 0).Runs u t 1 u.size :=
    (stash.sound 0 (show stash.exec u=some t from rfl)).1
  have full := Routine.seq_runs 0 read_ (Routine.seq_runs 0 bank
    (Routine.seq_runs 0 after_ (restored t)))
  have size : a.size=s.size := congrArg (fun x : Rows 6 => x.keys.card) heap
  have cap : u.size≤a.size+lineCount (update v p live).retired+1 := bank.output_size
  refine ⟨restoredRanks t,k,full.mono (by unfold lineCount;omega) ?_,room.heap,room.apart,ext,
    Solo.extend_layout ok ext room.release saved.saved saved.top saved.bottom,line.trans arg,
    saved.top,saved.bottom,l,r,patch,stack⟩
  change max s.size (max (a.size+lineCount (update v p live).retired+1) (max u.size u.size))≤_
  omega

end Marker
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
