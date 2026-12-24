module

public import DCH.Hull.ChartSlotOwnerPinSoloQueue
import Mathlib.Tactic

/-! Materialize the exact two-call tagged journal from the packed retirement stack and the repinned root. The same rows remain available for the next operation. -/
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

def publish : Code37 := .seq 0 build send

theorem Pinned.source (out : Pinned big at_ g book next s K)
    (ok : Lift.Layout c (v.erase p big live).ret d db ids s m z K nextMate (some fb)) :
    Writer.SourceOn (packedRows K nextMate) c z (s.reg 4) (changed v p big live) := by
  obtain ⟨_,_,_,_,sl,_,_⟩ := out.written
  obtain ⟨_,_,state⟩ := ok.ranks
  obtain ⟨ranks,_,_⟩ := erase_order v p big live
  have hit : Slot.target v p live∈(v.erase p big live).ret.data.frame.epoch.head.ranks.flatten :=
    by rw [ranks];exact Slot.target_active v p live
  rw [sl.root,←at_.stored]
  exact Writer.of_counted state.start.data.heap (PointsTo.counted (state.roots _ hit))
    (fun _ h => (ok.points _ (member h)).tagged_fixed)

set_option maxRecDepth 4096 in
theorem Pinned.publish_runs (out : Pinned big at_ g book next s K)
    (ok : Lift.Layout c (v.erase p big live).ret d db ids s m z K nextMate (some fb))
    (eq : s.heap=z ∪ frame) (dis : z.Disjoint frame)
    (arg : s.reg 33=incidence c p) (tag : c.tag=v.book.tag)
    (active : c.line (c.tag p)) (small : Short v p live)
    (stack : LineStack c (fixedRows K z nextMate) (s.reg 34) ((prior v p live).map c.tag).reverse) :
    let xs := changed v p big live
    let job := (Journal.emitErase v p big live).journal.ret
    ∃t k,publish.Runs s t (48*(j+1)+189*xs.length+122) (s.size+5*xs.length+2) ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧ Preserves z k ∧
      Lift.Layout c (v.erase p big live).ret d db ids t m k K nextMate (some fb) ∧
      ReadyQueue c (fixedRows K k nextMate) fb (t.reg 19) job := by
  obtain ⟨h,fixed,cuts⟩ := ok.cuts
  have bookends : Bookends c (fixedRows K z nextMate) fb s := cuts.reuse fixed.fixed rfl rfl
  obtain ⟨x,stored,occupied⟩ := ok.ranks
  have level : Header.Level (s.reg 5) j := by
    rw [←show x.reg 5=s.reg 5 from congrFun stored 0];exact occupied.state.ready.level
  obtain ⟨u,w,build_,mid,free,ext,release,hold,line,saved,issued⟩ :=
    build_runs s big level eq dis ok.ranks.release (packed_live occupied.start.data.heap) bookends (out.source ok) (upperChain_increasing _)
  rw [←saved] at stack
  have live_ : packedRows K nextMate ⊆ w.keys := by
    intro i hi
    obtain ⟨row,read⟩ := Finmap.mem_iff.mp (packed_live occupied.start.data.heap hi)
    exact Finmap.mem_of_lookup_eq_some (ext _ _ read)
  obtain ⟨t,k,send_,heap,sep,more,_,regs,top,bot,payload⟩ :=
    send_runs u hold mid free release (line.trans arg) active live_ (Writer.stack_more stack (Writer.restrict _ ext)) issued
  have keep := Writer.preserve ext more
  have both := Routine.seq_runs 0 build_ send_
  obtain ⟨_,_,res,_⟩ := out.before
  refine ⟨t,k,both.mono (by omega) (max_le (Nat.le_add_right ..)
    (Nat.add_le_add_right build_.output_size _)),heap,sep,keep,
    extend_layout ok keep ‹Release k (t.reg 25)› regs top bot,?_⟩
  rw [short_journal v p big live res.entry.seen small,←tag];exact payload

end Solo

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
