module

public import DCH.Hull.ChartGroupNativeCascade
import Mathlib.Tactic

/-! Publish a header and the two block roots in a fresh descriptor.
The old first slot and next header come from the original links. -/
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

open Kinetic.Tournament
variable {h j : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}

open Arena (front)
variable {js : List ℕ} {events : List (Outer.Birth rep)} {stop_ history : Word}

def stamped (s : Registers) (v : Fin 9 → Word) :=
  let upd := ((((((s.put 7 (.ptr (fresh s))).put 0 (v 0)).put 23 (.ptr (fresh s))).put 12 (v 3)).put
    4 (s.reg 13)).put 5 .nil).put 6 .nil
  let row := entry (s.reg 23) (s.reg 21) (s.reg 22) (s.reg 13) (v 0)
  marked ⟨upd.reg,s.heap.insert (fresh s) row⟩

def publish : Controller := .seq 11 addEntry (record.code 11)

theorem publish_runs (s : Registers) (ptr : s.reg 21=.ptr a)
    (hit : s.heap.lookup a=some v) (edge : v 3=front ids .nil) :
    let t := stamped s v
    publish.Runs s t 29 (s.size+1) ∧ Extends s.heap t.heap ∧
      t.heap.lookup (fresh s)=some (entry (s.reg 23) (s.reg 21) (s.reg 22) (s.reg 13) (v 0)) ∧
      At t ids (s.reg 20) ∧ t.reg 4=s.reg 13 ∧ t.reg 23=.ptr (fresh s) ∧ fresh s∉s.heap := by
  obtain ⟨run,free⟩ := addEntry_runs s
  let blank := fun _ : Fin 9 => Word.nil
  have old : a≠fresh s := fun eq => free (eq ▸ Finmap.mem_of_lookup_eq_some hit)

  have data : Function.update (Function.update (Function.update (Function.update
      (Function.update blank 0 (s.reg 23)) 1 (.ptr a)) 2 (s.reg 22)) 3 (s.reg 13)) 4 (v 0)=
      entry (s.reg 23) (.ptr a) (s.reg 22) (s.reg 13) (v 0) := by
    funext i;fin_cases i <;> rfl
  have ev : record.exec (extended s)=some (stamped s v) := by
    have read (r : Fin 9 → Word) : (s.heap.insert (fresh s) r).lookup a=some v :=
      (Finmap.lookup_insert_of_ne _ old).trans hit
    unfold blank at data
    simp [record,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,extended,
      ptr,read,data,mark_ok,stamped]
  refine ⟨(Routine.seq_runs 11 run (record.sound 11 ev).1).mono le_rfl
    (max_le le_rfl run.output_size),?_,Finmap.lookup_insert _,⟨edge,rfl,rfl,?_⟩,rfl,rfl,free⟩
  · intro i row rd
    exact (Finmap.lookup_insert_of_ne _ (fun eq : i=fresh s =>
      free (eq ▸ Finmap.mem_of_lookup_eq_some rd))).trans rd
  · change Slot.Batch.bit (v 3) (s.reg 20)=_
    rw [edge]

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
