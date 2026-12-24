module

public import DCH.Hull.ChartSlotOwnerPinSoloCollect
import Mathlib.Tactic

/-! Read the returned counted root and run the physical chunk, boundary and arc writer on this exact chain. -/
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
variable {u : Desk} {z k : Rows 6}

def restage : Note := assign (.copy 4 19)
def newSource : Note := ops [.read 21 1 5,.read 21 2 18,
  .assignment (.copy 7 17),.assignment (.copy 24 10),.assignment (.copy 23 11)]
def build : Code37 := .seq 0 (restage.code 0) (.seq 0 (saveRanks.code 0)
  (.seq 0 (Blocks.parameters.bank 25) (.seq 0 (newSource.code 0) (Writer.born.bank 17))))

set_option maxRecDepth 4096 in
theorem build_runs {protected_ : Finset ℕ} (s : Desk) (big : 256≤j)
    (level : Header.Level (s.reg 5) j) (eq : s.heap=w ∪ frame) (dis : w.Disjoint frame)
    (release : Release w (s.reg 25)) (off : protected_ ⊆ w.keys)
    (ends : Bookends c (Buckets.PairPage.mask w protected_) fb s)
    (points : Writer.SourceOn protected_ c w (s.reg 4) ps) (lt : Writer.Increasing ps) :
    ∃t k, build.Runs s t (48*(j+1)+189*ps.length+51) (s.size+5*ps.length) ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧ Preserves w k ∧ Release k (t.reg 15) ∧
      Shelved s t ∧ t.reg 33=s.reg 33 ∧ t.reg 34=s.reg 34 ∧
      Buckets.Stream.Input c (Buckets.PairPage.mask k protected_) fb c.tag (t.reg 16) (Writer.reports (rankBudget j) ps) := by
  let r := s.put 19 (s.reg 4)
  let a := savedRanks r
  have first : (restage.code 0).Runs s r 1 s.size :=
    (restage.sound 0 (show restage.exec s=some r from rfl)).1
  obtain ⟨b,step_,heap,vals,_⟩ := Blocks.parameters_runs (a.base (R:=12) (K:=25)) level big
  let u : Desk := b.extend (a.extra (R:=12) (K:=25))
  have bank := Blocks.parameters.bank_runs (a.extra (R:=12) (K:=25)) step_
  rw [Store.extend_base] at bank
  obtain ⟨i,row,ptr,rd,data,len⟩ := points
  have hit : u.heap.lookup i=some row := by
    have union_ : u.heap=w ∪ frame := heap.trans eq
    rw [union_,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd),rd]
  have start : u.reg 21=.ptr i := ptr
  let x := ((((u.put 5 (row 1)).put 18 (row 2)).put 17 (u.reg 7)).put 10 (u.reg 24)).put 11 (u.reg 23)
  have ev : newSource.exec u=some x := by
    simp [newSource,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,start,hit,x]
  have lo : Writer.Boundary c (Buckets.PairPage.mask w protected_) fb (x.reg 10) .bottom :=
    ends.bottom
  have hi : Writer.Boundary c (Buckets.PairPage.mask w protected_) fb (x.reg 11) .top :=
    ends.top
  have pos : 0<rankBudget j := Nat.add_pos_left (by decide) _
  obtain ⟨y,k,born_,room,ext,reports⟩ := Writer.born_runs (x.base (R:=20) (K:=17))
    (frame:=frame) ⟨heap.trans eq,dis,release,off⟩ data lt pos lo hi vals.ranks len
  let t : Desk := y.extend (x.extra (R:=20) (K:=17))
  have promoted := Writer.born.bank_runs (x.extra (R:=20) (K:=17)) born_
  rw [Store.extend_base] at promoted
  have full := Routine.seq_runs 0 first (Routine.seq_runs 0 (shelved r).1
    (Routine.seq_runs 0 bank (Routine.seq_runs 0 (newSource.sound 0 ev).1 promoted)))
  have size : u.size≤s.size := step_.output_size
  have cost : Script.cost newSource=10 := rfl
  refine ⟨t,k,full.mono ?_ ?_,room.heap,room.apart,ext,room.release,
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,reports⟩
  · omega
  · change max s.size (max s.size (max s.size (max u.size (u.size+_))))≤_
    omega

end Solo

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
