module

public import DCH.Hull.ChartGroupNativeKeep
import Mathlib.Tactic

/-! Retire all queue cells on the same native heap, leaving the
computed block in register thirteen and the caller records untouched. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical


open Slot.Primary (Root Present)
open Merger.Physical (Extends)
open JoinDelete.Physical.JoinFork (twoLevels)
open Outer (Block)
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J L : Rows 9} {a b i : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {x y root : Cell} {xs ys zs : List Cell} {l r out : Block rep} {bs : List (Block rep)}

variable {m k : Rows 6} {e : RecordFields.Extra 3}
  {s : Group.Mem} {p : Slot.Payload}

def redirect : Text := ops [.assignment (.copy 19 16),.assignment (.clear 19)]
def cleanup : Code := .seq 11 (redirect.code 11) (Arena.sweepFrom 16 7 0)

theorem cleanup_runs (s : Work) {ids : List ℕ} (unique : ids.Nodup)
    (scratch : Scratch s.heap ids) (start : s.reg 19=Arena.front ids .nil)
    (q : Root d s.heap out.lines (s.reg 13)) :
    ∃t,cleanup.Runs s t (4*ids.length+6) s.size ∧ t.heap=Arena.clearedRows s.heap ids ∧
      Nonempty (Root d t.heap out.lines (t.reg 13)) := by
  let u := (s.put 16 (s.reg 19)).put 19 .nil
  have ev : redirect.exec s=some u := by
    simp [redirect,ops,Script.exec,Atom.exec,Assignment.eval,u,Store.put]
  obtain ⟨t,sweep,heap,_,_,held⟩ :=
    Arena.sweepFrom_runs 0 u ids unique scratch.chain start rfl
  refine ⟨t,(Routine.seq_runs 11 (redirect.sound 11 ev).1 sweep).mono
    (by change 4+1+_≤_;omega) (max_le le_rfl le_rfl),heap,?_⟩
  have reg : t.reg 13=s.reg 13 := held 13
  rw [reg,heap]
  exact ⟨afterRelease scratch q⟩

theorem restored (buf : Buffer m k (xs++zs) a)
    (changed : Changes (RecordFields.heap e k) J zs) :
    Extends (RecordFields.heap e m)
      (Arena.clearedRows J ((xs++zs).map Cell.addr++[a])) := by
  intro i row rd
  have live : i∈m := by
    have hi : i∈(RecordFields.heap e m).keys := Finmap.mem_of_lookup_eq_some rd
    rw [RecordFields.keys] at hi;exact hi
  have before := wider _ buf i row rd
  have miss : i∉(xs++zs).map Cell.addr++[a] := fun hit => buf.outside _ hit live
  have away : i∉zs.map Cell.addr := by
    rw [List.map_append] at miss
    exact fun hit => miss (List.mem_append_left _ (List.mem_append_right _ hit))
  rw [Arena.clearedRows_lookup,ite_eq_right miss,changed.keep i
    (Finmap.mem_of_lookup_eq_some before) away,before]

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
