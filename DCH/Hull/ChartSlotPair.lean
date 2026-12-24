module

public import DCH.Hull.ChartSlotReserve
import Mathlib.Tactic

/-! Install a single encoded Join--Delete row from nine source
registers. Both writes preserve the arena links. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
open PointerMachine HeapFrame
open scoped Classical

abbrev Source := Fin 9 → Reg

def lowSource (hi : Reg) (args : Source) : Fin 5 → Reg := ![args 0,args 1,args 2,args 3,hi]
def highSource (args : Source) : Fin 5 → Reg := ![args 4,args 5,args 6,args 7,args 8]

def setPair (lo hi : Reg) (src : Source) : Program :=
  .seq 0 ((setPart lo (lowSource hi src)).code 0) ((setPart hi (highSource src)).code 0)

variable {m k frame : Rows 6} {a b : ℕ} {v : Record} {ds : List ℕ}

theorem live_after (change : Blocks.Rewrite m k ds) {i : ℕ} (live : i∈m) : i∈k := by
  change i∈k.keys
  rw [change.keys];exact live

theorem Pair.unchanged (ok : Pair m a b v) (change : Blocks.Rewrite m k ds)
    (lo : a∉ds) (hi : b∉ds) : Pair k a b v :=
  ok.move (change.outside a lo) (change.outside b hi)

theorem pair_runs (s : Work) (lo hi : Reg) (src : Source) (eq : s.heap=m ∪ frame)
    (loc : s.reg lo=.ptr a) (more : s.reg hi=.ptr b)
    (first_ : a∈m) (second : b∈m) (apart : a≠b) (source : s.reg ∘ src=v) :
    ∃k,(setPair lo hi src).Runs s ⟨s.reg,k ∪ frame⟩ 21 s.size ∧
      Blocks.Rewrite m k [a,b] ∧ Pair k a b v := by
  have lower_ : s.reg ∘ lowSource hi src=lower v b := by
    rw [←source];funext f;fin_cases f <;> first | rfl | exact more
  have upper_ : s.reg ∘ highSource src=upper v := by
    rw [←source];funext f;fin_cases f <;> rfl
  obtain ⟨w,left,step,low⟩ := setPart_runs s lo _ eq loc first_ lower_
  obtain ⟨y,right,done_,top⟩ := setPart_runs
    (⟨s.reg,w ∪ frame⟩ : Work) hi _ (m:=w) (frame:=frame) rfl more
    (live_after step second) upper_
  exact ⟨y,(Routine.seq_runs 0 left right).mono le_rfl (max_le le_rfl left.output_size),
    step.trans done_,low.move (done_.outside _ (mt List.mem_singleton.mp apart)),top⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
