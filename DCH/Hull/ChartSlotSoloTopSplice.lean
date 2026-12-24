module

public import DCH.Hull.ChartSlotSoloTopRoute
import Mathlib.Tactic

/-! The counted upper chain and its private source are spliced separately. The source header stores its directory in field 2, so only the first pass changes the count. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
open PointerMachine HeapFrame JoinDelete
open Merger.Physical (Cell)
open Merger.Physical.SharedHandle.Alignment (Item locate locate_mem addresses)
open Merger.Physical.SharedHandle.Creation (headers cells)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read)
open scoped Classical

variable {H K J : Rows 9} {i j n : ℕ} {x y : Cell} {e : Item} {p : Point}
variable {q : Model}

namespace Upper
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (Links nextAt)
variable {s t u : Machine} {node : ℕ} {d : JoinDelete.Physical.Directory} {v w stop tail : Word}
  {X Y Z : List Cell} {ps : List Point}
open Merger.Physical (head)
open Merger.Physical.SourceSplice (HasPayload)
open Merger.Physical.SharedHandle.Retained (read_live)
variable {dir l r : ℕ} {pre post xs : List Cell}

open JoinDelete.Physical
open Merger.Physical.SourceSplice (firstWord ptr headAddr lastAddr)
open RecordFields

structure Spliced (H K : Rows 9) (l : ℕ) (L R X : List Cell) (x : Cell) : Prop where
  keys : K.keys=H.keys
  thread : Thread K l (L++X++R)
  same : ∀i f,f≠1 → f≠8 → f≠7 → (i∉X.map Cell.addr ∨ f≠4) →
    FingerTree.Code.read K i f=FingerTree.Code.read H i f
  away : ∀i,i∉l::(L++x::R).map Cell.addr → i∉X.map Cell.addr → ∀f,
    FingerTree.Code.read K i f=FingerTree.Code.read H i f

theorem splice_runs {s : ExtractorMove.Local} (old : Thread s.heap l (pre++x::post))
    (chain : Merger.Physical.Chain s.heap 1 xs)
    (valid : ∀c∈xs,∃a,FingerTree.Code.read s.heap c.addr 3=some (.ptr a))
    (apart : (xs.map Cell.addr).Disjoint (l::(pre++x::post).map Cell.addr))
    (arg : s.reg 0=.ptr x.addr) (hd : s.reg 1=head xs) (root : s.reg 9=.ptr l) :
    ∃t,SlotSplice.program.Runs s t (19*xs.length+39) s.size ∧ Spliced s.heap t.heap l pre post xs x := by
  have refs (i : ℕ) : ∃a,i∈xs.map Cell.addr → FingerTree.Code.read s.heap i 3=some (.ptr a) := by
    by_cases hi : i∈xs.map Cell.addr
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hi
      obtain ⟨a,eq⟩ := valid c hc
      exact ⟨a,fun _ => eq⟩
    exact ⟨0,fun h => (hi h).elim⟩
  choose loc handles using refs
  obtain ⟨t,run,keys,linked,_,_,_,_,_,_,links_,fields,elsewhere⟩ :=
    SlotSplice.program_runs s l pre post xs x loc old chain handles apart arg hd root
  refine ⟨t,run,keys,linked,?_,elsewhere⟩
  intro i f front rear spare guard_
  by_cases mem : i∈xs.map Cell.addr
  · by_cases eq : f=3
    · subst f;exact (links_ i mem).trans (handles i mem).symm
    exact fields i f front rear spare (.inr ⟨eq,guard_.resolve_left (not_not.mpr mem)⟩)
  exact fields i f front rear spare (.inl mem)

def setup : Script16 := ops [.assignment (.copy 1 11),.assignment (.copy 5 12),
  .assignment (.copy 0 1),.assignment (.copy 2 0),.assignment (.copy 3 9)]
def switch : Script16 := ops [.assignment (.copy 0 13),.assignment (.copy 3 14),
  .assignment (.copy 9 15),.assignment (.copy 11 1),
  .assignment (.copy 12 0),.assignment (.copy 6 12),.assignment (.copy 10 9)]
def finish : Script16 := ops [.assignment (.copy 13 0),.assignment (.copy 14 1),
  .assignment (.copy 12 2),.assignment (.copy 15 4)]
def applyBoth : Code := .seq 0 (setup.code 0) (.seq 0 (Patch.program.bank 6)
  (.seq 0 (switch.code 0) (.seq 0 (SlotSplice.program.bank 6) (finish.code 0))))

theorem growing_both : Growing applyBoth := by
  have splice : Growing SlotSplice.program :=
    (script_effect true _ _).seq ((Patch.sweep_effect _ _).seq (Patch.splice_effect.seq
      ((script_effect true _ _).seq ((Patch.sweep_effect _ _).seq (script_effect true _ _) _) _) _) _) _
  exact (script_effect true _ _).seq ((Patch.effect.bank 6).seq
    ((script_effect true _ _).seq ((splice.bank 6).seq (script_effect true _ _) _) _) _) _

end Upper

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
