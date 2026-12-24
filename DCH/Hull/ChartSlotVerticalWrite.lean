module

public import DCH.Hull.ChartSlotVerticalWalk
import Mathlib.Tactic

/-! Every logical field update follows the packed mate link exactly when required. Register four is the sole scratch port. -/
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

variable {p r : Fin 37} {f : Fin 9} {value : Word}

def put (p : Fin 37) (f : Fin 9) (r : Fin 37) : Fragment :=
  if f.val<4 then ops [.write p (Lift.field f) r]
  else ops [.read p 4 4,.write 4 (Lift.field f) r]

def Held (s t : Machine) := ∀r : Fin 37,r≠4 → t.reg r=s.reg r

theorem Held.then_ (q : Held s t) (a : Held t u) : Held s u :=
  fun i ne => (a i ne).trans (q i ne)

theorem put_runs (ok : Ready s H mate m frame) (at_ : s.reg p=.ptr i)
    (live : i∈H.keys) (val : s.reg r=value) (ne : r≠4) (f : Fin 9) :
    let J := setField H i f value
    ∃t k,((put p f r).code 0).Runs s t 4 s.size ∧ Held s t ∧
      Ready t J mate k frame ∧ Kept H m mate J k mate := by
  obtain ⟨v,rd⟩ := Finmap.mem_iff.mp (show i∈H from live)
  obtain ⟨x,hx,_,write⟩ := Lift.logical ok.packed_ rd f
  obtain ⟨edit,pk⟩ := write value
  dsimp only
  rw [setField,rd]
  let k := m.insert (Lift.target i (mate i) f) (Function.update x (Lift.field f) value)
  have hit := ok.lookup hx
  have post (t : Machine) (heap : t.heap=k ∪ frame) (held : Held s t)
      (ev : (put p f r).exec s=some t) :
      ((put p f r).code 0).Runs s t 4 s.size ∧ Held s t ∧
       Ready t (H.insert i (Function.update v f value)) mate k frame ∧
       Kept H m mate (H.insert i (Function.update v f value)) k mate := by
    have steps : Script.cost (put p f r)≤4 := by
      unfold put;split
      · exact (by decide : 2 ≤ 4)
      · exact le_rfl
    exact ⟨((put p f r).sound 0 ev).1.mono steps le_rfl,held,
      ⟨heap,edit.away ok.dis,pk,(held 25 (by decide)).symm ▸ edit.keep ok.release⟩,
      Kept.write live edit⟩
  by_cases lo : f.val<4
  · let t : Machine := ⟨s.reg,k ∪ frame⟩
    refine ⟨t,k,post t rfl (fun _ _ => rfl) ?_⟩
    rw [Lift.target,ite_eq_left lo] at hit
    simp [put,lo,ops,Script.exec,Atom.exec,at_,hit,val,t,k,Lift.target,←Finmap.insert_union,←ok.heap]
  · obtain ⟨⟨_,hr,_,link⟩,_⟩ := ok.access rd
    let t : Machine := ⟨(s.put 4 (.ptr (mate i))).reg,k ∪ frame⟩
    refine ⟨t,k,post t rfl (fun j h => Function.update_of_ne h ..) ?_⟩
    rw [Lift.target,ite_eq_right lo] at hit
    simp [put,lo,ops,Script.exec,Atom.exec,at_,hr,link,hit,val,t,k,Lift.target,Store.put,
      Function.update_of_ne ne,←Finmap.insert_union,←ok.heap]

end Descent

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
