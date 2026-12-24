module

public import DCH.Hull.ChartSlotCompanionStart
import Mathlib.Tactic

/-! Run an eleven-field program over the native nine-field merger directory. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
open PointerMachine HeapFrame FingerTree.Code.Flow
open Merger.Physical.BridgeCode (Script Atom ops assign)
open scoped Classical

variable {R i j z b n : ℕ} {H K : Rows 11} {h k : Rows 9} {xs : Links}
  {w t : Word} {v : Fields} {r : Record}

variable {s u : Machine R} {reg : Fin R → Word} {p d : Fin R} {f : Fin 11}

def execute (P : Native R) : Call R :=
  .seq (head R) (setup R) (.seq (head R) (program P) (cleanup R))

theorem growing (P : Native R) : RecordFields.Growing (execute P) :=
  ((growing_allocate _).seq (RecordFields.script_effect true _ _) _).seq
    ((growing_program _).seq (growing_cleanup _) _) _

theorem execute_runs {P : Native R} (grow : RecordFields.Growing P)
    {t : Source R} {time peak} (ok : Opened s.heap s.reg)
    (go : P.Runs (source s) t time peak) :
    ∃u g,(execute P).Runs s u (43*time+15) (s.size+1+time) ∧
      (∀i∈s.heap.keys,g i=i) ∧ (∀i,u.reg (port i)=HeapFrame.word g (t.reg i)) ∧
      ∀i v,t.heap.lookup i=some v → u.heap.lookup (g i)=some (HeapFrame.row g (low v)) := by
  obtain ⟨begin_,view⟩ := setup_runs ok
  obtain ⟨v,g,K,ys,main,after,names,old,len⟩ := run grow go view (sealed ok)
  obtain ⟨u,finish,ports,rows⟩ := cleanup_runs after
  have sz := begin_.output_size
  have sz' := main.output_size
  refine ⟨u,g,(Routine.seq_runs (head R) begin_ (Routine.seq_runs (head R) main finish)).mono
    (by omega) (by omega),by simpa [source] using old,ports,?_⟩
  intro i v rd
  exact rows _ _ (names.localRow _ _ rd)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
