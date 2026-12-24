module

public import DCH.Hull.ChartSlotVerticalPorts
import Mathlib.Tactic

/-! A descent touches exactly the mate row of the chosen child occurrence. Its field zero represents logical field four, the return to the parent. -/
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

theorem step_runs (ok : Ready s H mate m frame)
    (on_ : Search s H base node i)
    (link : FingerTree.Code.read H i 5=some (.ptr j))
    (below : Vertical H base child j n) :
    let J := setField H j 4 (.ptr i)
    ∃t k,(step.code 0).Runs s t 13 s.size ∧ Untouched s t ∧
      Ready t J mate k frame ∧ Search t J base child j ∧ Kept H m mate J k mate := by
  obtain ⟨v,hit,parent⟩ := Option.map_eq_some_iff.mp below.origin.1.level
  obtain ⟨⟨a,ha,_,low⟩,_⟩ := ok.access hit
  obtain ⟨r,high,_,put⟩ := Lift.logical ok.packed_ hit 4
  change m.lookup (mate j)=some r at high
  have hp := ok.lookup high
  obtain ⟨edit,packed_⟩ := put (.ptr i)
  let k := m.insert (mate j) (Function.update r 0 (.ptr i))
  let J := H.insert j (Function.update v 4 (.ptr i))
  let t : Machine := ⟨(s.put 4 (.ptr (mate j))).reg,k ∪ frame⟩
  have more : Ready t J mate k frame := ⟨rfl,edit.away ok.dis,packed_,edit.keep ok.release⟩
  have fresh : J.lookup j=some (Function.update v 4 (.ptr i)) := Finmap.lookup_insert _
  obtain ⟨⟨a',ha',lo',_⟩,b',hb',hi'⟩ := more.access fresh
  have top : a' 2=.ptr child := lo'.trans parent
  have value : b' 1=v 5 := hi'
  have cursor : s.reg 3=.ptr j := Option.some.inj (on_.next.symm.trans link)
  let u := ((t.put 2 (.ptr j)).put 1 (.ptr child)).put 3 (v 5)
  let end_ := u.put 7 (marker (u.reg 3))
  have ev : (ops [.read 3 4 4,.write 4 0 2]).exec s=some t := by
    simp [ops,Script.exec,Atom.exec,Store.put,cursor,ha,low,hp,on_.cell,t,k,←Finmap.insert_union,←ok.heap]
  have tail : (ops [.assignment (.copy 3 2),.read 2 2 1,.read 4 1 3]).exec t=some u := by
    have last_ : t.reg 4=.ptr (mate j) := rfl
    have before : t.reg 3=.ptr j := cursor
    simp [ops,Script.exec,Atom.exec,Assignment.eval,Store.put,before,last_,ha',top,hb',value,u]
  have init : (ops [.read 3 4 4,.write 4 0 2,.assignment (.copy 3 2),
      .read 2 2 1,.read 4 1 3]).exec s=some u := by
    simp only [ops,Script.exec] at ev tail ⊢
    simpa [Atom.exec,Store.put,cursor,ha,low,hp,on_.cell,t,k,←Finmap.insert_union,←ok.heap] using tail
  have run : step.exec s=some end_ := by rw [step,Script.exec,init];exact flag_exec u on_.empty
  dsimp only
  rw [setField,hit]
  refine ⟨end_,k,(step.sound 0 run).1,?_,⟨more.heap,more.dis,more.packed_,more.release⟩,
    ⟨on_.base_,rfl,rfl,Option.map_eq_some_iff.mpr ⟨_,fresh,rfl⟩,on_.empty,rfl⟩,
    Kept.write (Finmap.mem_of_lookup_eq_some hit) edit⟩
  intro a ha
  rcases ha with rfl|rfl|large
  · rfl
  · rfl
  · have ne (i : Fin 37) (lt : i.val<8) : a≠i := fun eq => Nat.not_lt_of_ge large (eq.symm ▸ lt)
    simp [end_,t,u,Store.put,Function.update_of_ne (ne 1 (by decide)),Function.update_of_ne (ne 2 (by decide)),
      Function.update_of_ne (ne 3 (by decide)),Function.update_of_ne (ne 4 (by decide)),
      Function.update_of_ne (ne 7 (by decide))]

end Descent

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
