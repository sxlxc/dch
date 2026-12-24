module

public import DCH.Hull.ChartGroupProgram
import Mathlib.Tactic

/-! A rank visit takes an actual header pointer. The saved cursor
advances to the next rank before any of this rank’s slots are read. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical

open Arena (front)
open Kinetic.Tournament
variable {j h : ℕ} {m k z frame : Rows 6} {a b c : ℕ} {ids js : List ℕ}

variable {xs ys zs : List Cell} {x y : Cell} {s t : Mem} {u : Item}

variable {d : Slot.Table h} {xs' : List (Route h)} {r : Route h}
  {p : Slot.Payload} {roots : Route h → Slot.Payload}

abbrev Wide := PointerMachine.Store (12+1) 6
def visit : Script (12+1) 6 := ops [.read 12 0 7,.read 12 3 12]
def prepare : Routine (12+1) 6 := .seq 11 (visit.code 11) (program.bank 1)

def content (m : Rows 6) (d : Slot.Table h) (r : Route h) : Slot.Payload :=
  .atRow ((m.lookup (d.addr r)).getD blank)

theorem scattered (chain : Slot.Chain d.addr m xs') :
    Slot.Payload.Scattered (content m d) d m xs' := by
  intro r hr
  obtain ⟨row,rd⟩ := chain.lookup (List.mem_map.mpr ⟨r,hr,rfl⟩)
  exact ⟨row,rd,by simp [content,rd]⟩

theorem prepare_runs (s : Wide) (start : s.reg 12=.ptr a) (eq : s.heap=m ∪ frame)
    (hdr : Blocks.HeaderAt d.addr m a xs' (front ids .nil))
    (rows : Slot.Chain d.addr m xs') :
    ∃t b xs zs root,prepare.Runs s t (45*xs'.length+43) (s.size+2*(xs'.length+1)) ∧
      t.reg 12=front ids .nil ∧ Job s.heap t.base xs zs root b ∧
      xs.map Cell.value=leaves (payload s.base) (content m d) xs' ∧
      xs.length=xs'.length+1 ∧ zs.length=xs'.length := by
  obtain ⟨row,rd,head,_,_,link⟩ := hdr
  have lookup (i) (hi : i∈m) : s.heap.lookup i=m.lookup i := by
    rw [eq,Finmap.lookup_union_left hi]
  have hit := (lookup _ (Finmap.mem_of_lookup_eq_some rd)).trans rd
  let u := (s.put 7 (Slot.first d.addr xs')).put 12 (front ids .nil)
  have ev : visit.exec s=some u := by
    simp [visit,ops,Script.exec,Atom.exec,Store.put,head,link,start,hit,u]

  have path : Slot.Chain d.addr u.heap xs' := by
    apply rows.mono
    intro i hi
    obtain ⟨_,found⟩ := rows.lookup hi
    exact lookup _ (Finmap.mem_of_lookup_eq_some found)
  have stored : Slot.Payload.Scattered (content m d) d u.heap xs' := by
    intro r hr
    obtain ⟨v,read_,data⟩ := scattered rows r hr
    exact ⟨v,(lookup _ (Finmap.mem_of_lookup_eq_some read_)).trans read_,data⟩
  obtain ⟨v,b,xs,zs,root,run,job,items,inputs,joins⟩ := program_runs u.base rfl path stored
  have bank := program.bank_runs u.extra run
  rw [Store.extend_base] at bank
  refine ⟨v.extend u.extra,b,xs,zs,root,
    (Routine.seq_runs 11 (visit.sound 11 ev).1 bank).mono (by change 4+1+(45*xs'.length+38)≤_;omega)
      (max_le (Nat.le_add_right ..) le_rfl),?_,?_,items,inputs,joins⟩
  · change (v.extend u.extra).reg (Fin.natAdd 12 (0:Fin 1))=_
    simp only [Store.extend,Fin.addCases_right];rfl
  · rw [Store.base_extend];exact job

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group
