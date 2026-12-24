module

public import DCH.Hull.ChartSlotOwnerPinSoloBuild
import Mathlib.Tactic

/-! Allocate two linked calls in journal order with the precise retirement stack, ordered report stream and final erase ticket. Return all rank registers. -/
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

open Buckets.Packet (LineStack)
variable {u : Desk} {z k : Rows 6} {lines : List ℕ} {reports : List Sentinels.Symbolic.Report}

def erasePacket : Note := ops [.assignment (.clear 0),.assignment (.constant 1 1),
  .assignment (.copy 33 2),.assignment (.clear 3)]
def changePacket : Note := ops [.assignment (.copy 7 0),.assignment (.clear 1),
  .assignment (.copy 34 2),.assignment (.copy 16 3)]
def pickFirst : Note := assign (.copy 7 16)
def send : Code37 := .seq 0 (erasePacket.code 0) (.seq 0 (Writer.push.bank 21)
  (.seq 0 (changePacket.code 0) (.seq 0 (Writer.push.bank 21)
    (.seq 0 (pickFirst.code 0) (returnRanks.code 0)))))

set_option maxRecDepth 4096 in
theorem send_runs {protected_ : Finset ℕ} (s : Desk) (hold : Shelved u s)
    (eq : s.heap=w ∪ frame) (dis : w.Disjoint frame)
    (release : Release w (s.reg 15)) (arg : s.reg 33=incidence c p)
    (active : c.line (c.tag p)) (off : protected_ ⊆ w.keys)
    (stack : LineStack c (Buckets.PairPage.mask w protected_) (s.reg 34) lines.reverse)
    (payload : Buckets.Stream.Input c (Buckets.PairPage.mask w protected_) fb c.tag (s.reg 16) reports) :
    ∃t k, send.Runs s t 70 (s.size+2) ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧ Preserves w k ∧ Release k (t.reg 25) ∧
      Saved (ports u) (ports t) ∧ t.reg 35=u.reg 35 ∧ t.reg 36=u.reg 36 ∧
      ReadyQueue c (Buckets.PairPage.mask k protected_) fb (t.reg 19) [.publish lines reports,.erase (c.tag p)] := by
  let a := (((s.put 0 .nil).put 1 (.scalar 1)).put 2 (s.reg 33)).put 3 .nil
  have ev : erasePacket.exec s=some a := rfl
  obtain ⟨x,z,i,row,run,mid,ext,ptr,rd,fields,_⟩ :=
    Writer.protected_push (a.base (R:=16) (K:=21)) (m:=w) (frame:=frame) ⟨eq,dis,release,off⟩
  let b : Desk := x.extend (a.extra (R:=16) (K:=21))
  let q := (((b.put 0 (b.reg 7)).put 1 .nil).put 2 (b.reg 34)).put 3 (b.reg 16)
  have put : changePacket.exec b=some q := rfl
  obtain ⟨y,k,j,fst_,run',room,more,ptr',rd',data,_⟩ :=
    Writer.protected_push (q.base (R:=16) (K:=21)) (m:=z) (frame:=frame) ⟨mid.heap,mid.apart,mid.release,mid.live⟩
  let v : Desk := y.extend (q.extra (R:=16) (K:=21))
  let l := v.put 16 (v.reg 7)
  have final_ : pickFirst.exec v=some l := rfl
  have bank₁ := Writer.push.bank_runs (a.extra (R:=16) (K:=21)) run
  have bank₂ := Writer.push.bank_runs (q.extra (R:=16) (K:=21)) run'
  rw [Store.extend_base] at bank₁ bank₂
  have full := Routine.seq_runs 0 (erasePacket.sound 0 ev).1 (Routine.seq_runs 0 bank₁
    (Routine.seq_runs 0 (changePacket.sound 0 put).1 (Routine.seq_runs 0 bank₂
      (Routine.seq_runs 0 (pickFirst.sound 0 final_).1 (restored l)))))
  have kept := Writer.preserve ext more
  have fixed : Shelved u l := ⟨hold.level,hold.root,hold.lo,hold.hi,hold.rel,hold.top,hold.bottom⟩
  have presentation : Writer.Presents c (Buckets.PairPage.mask w protected_) fb (fst_ 2) (fst_ 3) (.publish lines reports) :=
    by rw [show fst_ 2=s.reg 34 from data 2,show fst_ 3=s.reg 16 from data 3];exact ⟨stack,payload⟩
  refine ⟨restoredRanks l,k,full.mono (by decide) ?_,room.heap,room.apart,kept,room.release,
    fixed.saved,hold.top,hold.bottom,j,fst_,ptr',rd',⟨data 1,presentation.kept kept⟩,
    i,row,(data 0).trans ptr,Writer.restrict _ more _ _ rd,⟨fields 1,(fields 2).trans arg,fields 3,active⟩,fields 0⟩
  have cap : b.size≤s.size+1 := run.output_size
  have cap' : v.size≤b.size+1 := run'.output_size
  change max s.size (max (s.size+1) (max b.size (max (b.size+1) (max v.size v.size)))) ≤ _
  omega

end Solo

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
