module
public import DCH.Unified.Merger.SpineFront.WashPorts
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

namespace Sweep
open ArchivePath Crossing
open FingerTree24Mut (Step)
variable {x : Data} {tab : IncidentTable} {s t : State} {h g k f : Heap}
  {p v : Loc} {flip : Bool} {z : SiteData} {q : Port} {high hit : Bool}

def Held (a b : Port → Word) := ∀ i : Port,
  i ∈ Crossing.raw ∨ i ∈ Crossing.slots ∨ i = 31 ∨ i = 46 ∨ i = 4 → b i = a i

theorem preserve {a b : Port → Word} {lo hi : Loc} {root : ℕ} (kept : Held a b)
    (snap : Snapshot x lo p hi root a) :
    Snapshot x lo p hi root b ∧ Crossing.slots.map b = Crossing.slots.map a := by
  have eq := List.map_congr_left (l:=Crossing.slots) (fun i m => kept i (by tauto))
  refine ⟨⟨(kept _ (by tauto)).trans snap.top,(kept _ (by tauto)).trans snap.node,
    fun j m => ?_,fun j m => ?_,fun i => by rw [eq];exact snap.image _⟩,eq⟩
  · rw [kept j (by tauto),kept (src j) (.inl ((show ∀ k ∈ Crossing.slots, src k ∈ raw by decide) _ m))]
    exact snap.links _ m
  rw [kept j (by tauto)]
  exact snap.inputs _ m

theorem fill_runs (u : FrontMem) :
    ∃ v, (fill.toRoutine (arg 19)).Runs u v 70 u.size ∧ frontBase v = frontBase u ∧
      Held (extraState u).reg (extraState v).reg ∧ (extraState v).reg 0 = .nil ∧
      sitePorts.map (extraState v).reg = Crossing.slots.map (extraState u).reg ++
        Extract.cells.map (low (core (frontBase u))).reg ++ [.nil,.nil] := by
  let w := ((u.put (extraPort 0) .nil).put (extraPort 122) .nil).put (extraPort 123) .nil
  obtain ⟨v,run,hp,keep,vals⟩ := copy_exec (u:=w) (js:=sinks) (is:=sources)
    (by decide) (by decide) (fun _ m => outside_src (.inl m))
  have go : fill.exec u = some v := by
    rw [fill,Step.exec,Step.exec,Option.bind_some,Step.exec,Step.exec,Option.bind_some,
      Step.exec,Step.exec,Option.bind_some];exact run
  have run' := (Step.sound _ (arg 19) go).1
  have small : fill.cost ≤ 70 ∧ fill.allocs = 0 := by decide
  rw [small.2,Nat.add_zero u.size] at run'
  have saved (i) (n : i ∉ sinks) : (extraState v).reg i = (extraState w).reg i :=
    keep _ (by simpa [extraPort.injective.eq_iff] using n)
  have same (i) (n : i ∈ sources) : w.reg i = u.reg i := by
    have no {j} (m : j ∈ ([0,122,123] : List Port)) : i ≠ extraPort j :=
      fun e => outside_src (.inr m) (e ▸ n)
    simp [w,Store.put,no (j:=0) (by simp),no (j:=122) (by simp),no (j:=123) (by simp)]
  refine ⟨v,run'.mono small.1 le_rfl,(Store.mk.injEq ..).mpr ⟨?_,hp⟩,?_,
    ?_,?_⟩
  · funext i
    change v.reg (Fin.castAdd 124 i) = u.reg (Fin.castAdd 124 i)
    rw [keep _ (by
      rintro hit
      obtain ⟨j,_,eq⟩ := List.mem_map.mp hit
      exact extra_off i j eq.symm)]
    simp [w,Store.put,extra_off]
  · intro j m
    have off := (show ∀ i : Port, i ∈ raw ∨ i ∈ Crossing.slots ∨ i = 31 ∨ i = 46 ∨ i = 4 →
      i ∉ sinks ∧ i ≠ 0 ∧ i ≠ 122 ∧ i ≠ 123 by decide) j m
    rw [saved _ off.1]
    change w.reg (extraPort j) = _
    simp [w,Store.put,extraPort.injective.eq_iff,off.2];rfl
  · rw [saved 0 (by decide)]
    change w.reg (extraPort 0) = _
    simp +decide [w,Store.put,extraPort.injective.eq_iff]
  rw [show sitePorts = sinks ++ [122,123] from rfl,List.map_append,vals,
    List.map_congr_left same,List.map_cons,List.map_cons,saved 122 (by decide),saved 123 (by decide)]
  change _ ++ [w.reg (extraPort 122),w.reg (extraPort 123)] = _
  simp only [w,Store.put,Function.update_self,Function.update_of_ne (extraPort.injective.ne
    (show (122:Port) ≠ 123 by decide)),sources,List.map_append,List.map_map]
  rfl

end Sweep

end DCH.Unified.Merger.SpineFront
