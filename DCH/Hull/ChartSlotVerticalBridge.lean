module

public import DCH.Hull.ChartSlotVerticalBoot
import Mathlib.Tactic

/-! Translate a native merger trace on the actual packed heap. Return addresses and rank registers survive the call, which pays for all six-field allocations. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical.SourceSplice (setField set_keys set_read)
open scoped Classical
variable {H K J : Rows 9} {base node i j n : ℕ}

namespace Descent
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Lift (Kept)

variable {s t u : Machine} {m k z frame : Rows 6} {mate : ℕ → ℕ}
  {b parent child leaf last : ℕ}

open Lift (Host Raw Code)
variable {M : Lift.Code 10} {b₀ : Lift.Raw 10} {cap ticks : ℕ}

def restore : Fragment := ops [.assignment (.copy 11 25),.assignment (.copy 15 11),
  .assignment (.copy 16 8),.assignment (.copy 17 2),.assignment (.copy 18 3),
  .assignment (.copy 20 5),.assignment (.copy 21 10)]

def restored (s : Machine) :=
  let a := (((s.put 25 (s.reg 11)).put 11 (s.reg 15)).put 8 (s.reg 16)).put 2 (s.reg 17)
  ((a.put 3 (s.reg 18)).put 5 (s.reg 20)).put 10 (s.reg 21)

def execute (M : Lift.Code 10) : Program :=
  .seq 0 (boot.code 0) (.seq 0 ((Lift.program M).bank 25) (restore.code 0))

structure Reply (s t : Machine) (b₀ : Lift.Raw 10) (H K : Rows 9) (g : Names) : Prop where
  image : Embeds g ∅ b₀.heap K
  old : ∀i∈H.keys,g i=i
  closed : Lift.Closed K
  packet : t.reg 0=word g (b₀.reg 0)
  parent : t.reg 2=s.reg 3
  child : t.reg 3=s.reg 2
  keep : ∀r : Fin 37,r∈[5,8,10,11,12,13,14,33,35,36] → t.reg r=s.reg r

set_option maxRecDepth 4096 in
theorem execute_runs (safe : RecordFields.Growing M)
    (initial : Lift.Start (small (startAt s)) m frame H mate)
    (init : (boot.code 0).Runs s (startAt s) 28 s.size)
    (step : M.Runs (raw (startAt s) H) b₀ ticks cap) :
    ∃t k K next,∃g : Names, (execute M).Runs s t (7*ticks+44) (s.size+2*(cap-H.keys.card)) ∧
      Ready t K next k frame ∧ Kept H m mate K k next ∧ Reply s t b₀ H K g := by
  obtain ⟨u,k,g,K,next,walk,rec_⟩ := Lift.translated safe step initial.ready initial.data
  let x := Store.extra (R:=12) (K:=25) (startAt s)
  let y := u.extend x
  have bank := (Lift.program M).bank_runs x walk
  unfold x small at bank
  rw [Store.extend_base] at bank
  have ev : restore.exec y=some (restored y) := rfl
  have call := Routine.seq_runs 0 init (Routine.seq_runs 0 bank (restore.sound 0 ev).1)
  have time : restore.cost=14 := rfl
  have room : y.size≤s.size+2*(cap-H.keys.card) := walk.output_size
  refine ⟨restored y,k,K,next,g,call.mono (by omega) ?_,
    ⟨rec_.heap.union,rec_.heap.disjoint,rec_.heap.heap,rec_.heap.release⟩,rec_.retains,
    rec_.image,rec_.held,rec_.closed,rec_.heap.ports 0,rfl,rfl,?_⟩
  · change max s.size (max (s.size+2*(cap-H.keys.card)) y.size)≤_
    omega
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end Descent

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
