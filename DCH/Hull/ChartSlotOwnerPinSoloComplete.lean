module

public import DCH.Hull.ChartSlotOwnerPinSoloPublish
import Mathlib.Tactic

/-! A continuous six-field run through the complete short-block visible erase branch. Every command carries its own bounds and the output includes the exact tagged journal. -/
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

def complete : Code37 := .seq 0 collect (.seq 0 pinned publish)

structure Trip (big : 256≤j) (at_ : At v p live db m fork side) (g : Point → ℕ)
    (book next : Rows 6) (s t : Desk) (K : Rows 9) : Prop where
  path : let old := (prior v p live).length
         let cur := (changed v p big live).length
         let n := (report S T side p).length
         ∃a b,collect.Runs s a (35*old+53) (s.size+old) ∧
           pinned.Runs a b (1114*n+2074) (a.size+8*n) ∧
           Pinned big at_ g book next b K ∧
           publish.Runs b t (48*(j+1)+189*cur+122) (b.size+5*cur+2)

set_option maxRecDepth 4096 in
theorem complete_runs (v : Tagged hs hp j) (p : Point) (big live)
    (s : Desk) (ok : Lift.Layout c v d db ids s m w H mate (some fb))
    (eq : s.heap=w ∪ (book ∪ frame)) (dis : w.Disjoint (book ∪ frame))
    (apart : book.Disjoint frame) (old : Pins v db g book m H d) (origin : Origin c g frame p)
    (arg : s.reg 33=incidence c p) (tag : c.tag=v.book.tag)
    (seen : Visible v p live) (bottom : ¬rankZero v p live)
    (issued : At v p live db m fork side) (fr : Context issued T₀)
    (dir : Directory c g book frame (v.erase p big live).ret.data.live)
    (small : Short v p live) :
    let job := Journal.emitErase v p big live
    let prev := (prior v p live).length
    let cur := (changed v p big live).length
    let n := (report S T side p).length
    let price := 35*prev+189*cur+1114*n+48*j+2299
    let extra := prev+8*n+5*cur+2
    ∃t z K nextMate next,complete.Runs s t price (s.size+extra) ∧
      t.heap=z ∪ (next ∪ frame) ∧ z.Disjoint (next ∪ frame) ∧ next.Disjoint frame ∧
      Lift.Layout c (v.erase p big live).ret d db ids t m z K nextMate (some fb) ∧
      Kept H w mate K z nextMate ∧ Pins (v.erase p big live).ret db g next m K d ∧
      ReadyQueue c (fixedRows K z nextMate) fb (t.reg 19) job.journal.ret ∧ Trip big issued g book next s t K := by
  obtain ⟨a,k,collect_,ah,ad,ext,ready,line,_,_,stack⟩ := collect_runs s ok eq dis apart old origin arg seen
  obtain ⟨b,z,K,μ,next,step_,bh,bd,sep,lay,keep,receipt,arg',saved,_,_,_⟩ :=
    pinned_runs v p big live a ready ah ad apart old origin line seen bottom issued fr dir
  rw [←saved] at stack
  have available := Writer.stack_more stack (protected_stack keep)
  obtain ⟨t,l,last,heap,free,more,valid,queue⟩ := receipt.publish_runs lay bh bd arg' tag
    (ok.points _ live).active small available
  have full := Routine.seq_runs 0 collect_ (Routine.seq_runs 0 step_ last)
  have safe := ((outside_more ext H mate).trans keep).trans (outside_more more K μ)
  have cap := collect_.output_size
  have cap' := step_.output_size
  refine ⟨t,l,K,μ,next,full.mono ?_ ?_,heap,free,sep,valid,safe,receipt.positions,queue,
    ⟨a,b,collect_,step_,receipt,last⟩⟩
  · dsimp only [report];omega
  · dsimp only [report];omega

end Solo

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
