module

public import DCH.Hull.ChartSlotOwnerPinSoloWait
import Mathlib.Tactic

/-! One output-sensitive owner publication step. Use the returned right boundary for the guard. -/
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

open Merger.Physical (head)
variable {xs ys left : List Merger.Physical.Cell} {q : Merger.Physical.Cell} {stop : Word}

/-- Stop at the first *surviving* occurrence on the right, even when the report
is empty. No record in the rest of the block is scanned. -/
def test_ : Comparison 37 := .equal 2 1
def place_ : Code37 := .seq 0 (place.code 0) ((assign (.clear 1) : Note).code 0)
def placeFresh : Code37 := .repeatWhile test_ 0 place_

def Mark (s : Desk) (stop : Word) :=
  s.reg 3=stop ∧ test_.target s=some (decide (s.reg 0≠stop))
def mark (s : Desk) := s.put 2 (Slot.Batch.bit (s.reg 0) (s.reg 3))

theorem prepared (s : Desk) :
    flag.exec s=some (mark s) ∧ Mark ((mark s).put 1 .nil) (s.reg 3) := by
  by_cases eq : s.reg 0=s.reg 3 <;>
    simp [flag,assign,Script.exec,Atom.exec,Assignment.eval,Comparison.target,Store.put,
      Slot.Batch.bit,mark,eq,Mark,test_]

theorem place_step (s : Desk) (ok : Layout book w frame s) (on_ : Mark s stop)
    (packed_ : Packed H w mate) (cursor : s.reg 0=.ptr q.addr)
    (src : Merger.Physical.Chain H 1 (q::xs))
    (label : q.base=d.base q.point) (tagged : Writer.TaggedBase c w d q.point)
    (addr : Origin c g frame q.point) (here : g q.point∈book) :
    ∃t v,place_.Runs s t 20 s.size ∧
      Layout (book.insert (g q.point) (pairedRow v (s.reg 8) q.addr)) w frame t ∧
      book.lookup (g q.point)=some v ∧ Held s t ∧ Mark t stop ∧ t.reg 0=Merger.Physical.head xs := by
  obtain ⟨row,h,base,next_,_⟩ := src
  obtain ⟨v,hit,low⟩ := (packed_.at_ _ _ h).low
  obtain ⟨u,a,rd,link,card⟩ := tagged
  obtain ⟨x,read_,_,_,_,line⟩ := card.data
  rw [Writer.mask_nil] at read_
  obtain ⟨r,cell,ref⟩ := addr
  obtain ⟨z,found⟩ := Finmap.mem_iff.mp here
  let k := book.insert (g q.point) (pairedRow z (s.reg 8) q.addr)
  let t : Desk := ⟨((s.put 1 (.ptr (g q.point))).put 0 (v 1)).reg,k ∪ (w ∪ frame)⟩
  have edit : Blocks.Rewrite book k [g q.point] := Blocks.Rewrite.patch found rfl
  have lay : Layout k w frame t := ⟨rfl,edit.away ok.apart,ok.dis⟩
  have hh : (s.heap.insert (g q.point) (pairedRow z (s.reg 8) q.addr)).lookup q.addr=some v := by
    rw [ok.heap,Finmap.insert_union];exact lay.saved hit
  have base' : v 0=.ptr (d.base q.point) := (low 0).trans (base.trans (congrArg Word.ptr label))
  have ev : (ops [.read 0 0 1,.read 1 5 1,.read 1 3 1,.read 1 3 1,
      .write 1 0 8,.write 1 1 0,.read 0 1 0]).exec s=some t := by
    unfold pairedRow at hh
    simp [ops,Script.exec,Atom.exec,Store.put,cursor,ok.saved hit,base',ok.saved rd,link,
      ok.saved read_,line,ok.resident cell,ref,ok.lookup found,hh,t,k,pairedRow,←Finmap.insert_union,←ok.heap]
  have test_ := prepared t
  have run : place.exec s=some (mark t) := by rw [place,Script.exec,ev];exact test_.1
  have clear_ : (assign (.clear 1) : Note).exec (mark t)=some ((mark t).put 1 .nil) := rfl
  have full := Routine.seq_runs 0 (place.sound 0 run).1 ((assign (.clear 1) : Note).sound 0 clear_).1
  have post : Mark ((mark t).put 1 .nil) stop := by rw [←on_.1];exact test_.2
  refine ⟨_,_,full.mono (by decide) (max_le le_rfl (place.sound 0 run).1.output_size),
    ⟨lay.heap,lay.apart,lay.dis⟩,found,?_,post,
    (low 1).trans next_⟩
  intro j hj
  have ne (i : Fin 37) (lt : i.val<4) : j≠i := fun eq => (Nat.not_lt_of_ge hj) (eq.symm ▸ lt)
  simp [t,mark,Store.put,Function.update_of_ne (ne 0 (by decide)),
    Function.update_of_ne (ne 1 (by decide)),Function.update_of_ne (ne 2 (by decide))]



end Solo

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
