module

public import DCH.Hull.ChartSlotArchiveCleared
public import DCH.Hull.ChartSlotGroveHiddenTicket
import Mathlib.Tactic

/-! A hidden deletion clears the origin flag before issuing its retirement command. -/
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

open Buckets (Config)
variable {c : Config}

open IntervalTree.BucketMemory.Native.Historical (Preserves)
open IntervalTree.Sentinels.Symbolic.RecordKeys (Row)
open Merger.Physical.BridgeCode (Script Atom ops assign)
variable {k z : Rows 6} {p : Point} {v : Tagged hs hp j}
  {fb : IntervalTree.Sentinels.Symbolic.RecordKeys.Row}


open Buckets
open Buckets.Lines (Bench Code39)
open IntervalTree.BucketMemory.Native (storage loc_mem)
variable {book book' : Rows 6} {g f : Point → ℕ} {T : TicketBook}
  {r : Option FallbackRow} {s t : Bench} {b : Config} {ln : Lines.Links}


variable {td te : TicketTree.Directory} {xs ys : List ℕ} {P : ℕ}
  {u : Bench} {q : Point} {charge : ℕ}
  {past : Grove.Archived rep j} {L : Finset Point} {K : Rows 9} {next : ℕ → ℕ}
  {d' : JoinDelete.Physical.Directory}


namespace Owner

def clearOrigin : Note :=
  ops [.read 33 3 32,.assignment (.clear 34),.write 32 2 34]

def hidden : Code37 := .seq 0 (clearOrigin.code 0) retireTicket

set_option maxRecDepth 4096 in
theorem hidden_runs (s : Desk) (lay : Layout book w frame s)
    (rel : Release w (s.reg 25)) (at_ : Origin c g frame p)
    (ptr : s.reg 33=incidence c p) (active : c.line (c.tag p))
    (mem : g p∈book) (fb : Fallback) :
    ∃t k next,hidden.Runs s t 40 (s.size+1) ∧ t.heap=k ∪ (next ∪ frame) ∧
      k.Disjoint (next ∪ frame) ∧ Stamp g p .nil book next ∧ Preserves w k ∧ Release k (t.reg 25) ∧
      handles (ports t)=Function.update (handles (ports s)) 5 (t.reg 25) ∧
      t.reg 35=s.reg 35 ∧ t.reg 36=s.reg 36 ∧
      ReadyQueue c k fb (t.reg 19) [.erase (c.tag p)] := by
  obtain ⟨row,rd,key⟩ := at_
  obtain ⟨o,hq⟩ := Finmap.mem_iff.mp mem
  let next := book.insert (g p) (Function.update o 2 .nil)
  let x : Desk := ⟨((s.put 32 (.ptr (g p))).put 34 .nil).reg,next ∪ (w ∪ frame)⟩
  have edit : Stamp g p .nil book next := ⟨_,hq,rfl⟩
  have post : Layout next w frame x := ⟨rfl,edit.rewrite.away lay.apart,lay.dis⟩
  have ev : clearOrigin.exec s=some x := by
    simp [clearOrigin,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,ptr,incidence,
      lay.resident rd,key,lay.lookup hq,x,next,←Finmap.insert_union,←lay.heap]
  obtain ⟨heap,split_,dis⟩ := post.assemble
  obtain ⟨run,size⟩ := clearOrigin.sound 0 ev
  obtain ⟨t,k,body,union,apart,ext,release,same,top,bot,queue⟩ :=
    retireTicket_runs x c fb p heap split_ rel ptr active
  have addr : handles (ports x)=handles (ports s) := by funext i;fin_cases i <;> rfl
  rw [addr] at same
  exact ⟨t,k,next,(Routine.seq_runs 0 run body).mono (by decide) (by omega),union,apart,edit,
    ext,release,same,top,bot,queue⟩

end Owner

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
