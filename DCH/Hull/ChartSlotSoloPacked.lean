module

public import DCH.Hull.ChartSlotSoloRename
import Mathlib.Tactic

/-! Translate this exact replacement to the six-field arena, charging every allocation. Both physical output rows for each new occurrence are part of the new release list. -/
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

open RecordFields
variable {s : Lift.Host 16} {d : JoinDelete.Physical.Directory} {slot node : ℕ}
  {m frame : Rows 6} {mate : ℕ → ℕ}

theorem growing (side : Bool) : Growing (replace side) := by
  have one : Growing issue := Lift.checked_alloc.seq (script_effect true _ _) _
  have step : Growing turn := (script_effect true _ _).seq
    (one.seq (script_effect true _ _) _) _
  have loop : Growing walk := step.loop _ _
  exact (script_effect true _ _).seq (loop.seq (script_effect true _ _) _) _

theorem packed (initial : Lift.Start s m frame H mate) (old : q.Ready H)
    (entry : Entry q d H node slot)
    (arg : s.reg 2=.ptr slot) (parent : s.reg 3=.ptr node) (dir : s.reg 9=.ptr q.dir) :
    let L := q.revealed
    ∃t k K next,(Lift.program (replace q.right)).Runs s t (245*L.length+287) (s.size+2*L.length) ∧
      Lift.Start t k frame K next ∧ Lift.Kept H m mate K k next ∧
      Returned q d H K node (t.reg 0) ∧
      ∀i : Fin 16,i∈[1,2,3,9,10] → t.reg (Lift.reg i)=s.reg (Lift.reg i) := by
  obtain ⟨u,run,post,held⟩ := replace_runs (s:=Lift.window s H) old entry arg parent dir
  rw [q.replacement,q.report] at run
  obtain ⟨t,k,g,K,next,sim,result⟩ := Lift.translated (growing q.right) run initial.ready initial.data
  have actual := post.rename old entry initial.ready.1 result.image result.held
  have opened := Lift.opened_out run initial.ready (growing q.right)
  have fixed := Lift.renamed_opened (a:=u) opened result.image
  have eq : t.reg ∘ Lift.reg=HeapFrame.row g u.reg := funext result.heap.ports
  dsimp only
  refine ⟨t,k,K,next,sim.mono (by omega) ?_,
    ⟨by rw [eq];exact fixed,by rw [eq];exact result.heap⟩,result.retains,?_,?_⟩
  · change s.size+2*(H.keys.card+q.revealed.length-H.keys.card)≤_
    omega
  · change Returned q d H K node (t.reg (Lift.reg 0))
    rw [result.heap.ports];exact actual
  · intro i hi
    rw [result.heap.ports,HeapFrame.row_apply,held i hi]
    change word g (s.reg (Lift.reg i))=_
    cases h : s.reg (Lift.reg i) with
    | ptr a => exact congrArg Word.ptr (result.held a (initial.ready.2 i a h))
    | nil | scalar => rfl

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
