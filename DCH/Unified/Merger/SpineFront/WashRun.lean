module
public import DCH.Unified.Merger.SpineFront.WashCover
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
variable {ws : Port → Word} {ds : List Visit} {d : Visit} {root : ℕ} {base old : Heap}
  (live : ViewGraph x root base old tab) (mp : p ∈ x.all)
  (sp : Split s.heap h f) (path : LaneAccess x tab p flip h)
  (nil : s.reg 0 = .nil) (guard : s.reg 4 = .ptr p.cache)
  (same : ∀ j ∈ sitePorts, s.reg j = ws j)

def work := Work sitePorts
def run (flip : Bool) := (batch flip work).toRoutine 0

theorem price (flip : Bool) (ds : List Visit) :
    (batch flip ds).cost ≤ 300 * ds.length ∧ (batch flip ds).allocs = 0 := by
  induction ds with
  | nil => exact ⟨le_rfl,rfl⟩
  | cons d ds ih =>
    obtain ⟨i,b,c⟩ := d
    have fee : (perform flip ⟨i,b,c⟩).cost ≤ 299 ∧ (perform flip ⟨i,b,c⟩).allocs = 0 := by
      cases flip <;> cases c
      · exact (by decide : (perform false ⟨0,false,false⟩).cost ≤ 299 ∧
          (perform false ⟨0,false,false⟩).allocs = 0)
      · exact (by decide : (perform false ⟨0,false,true⟩).cost ≤ 299 ∧
          (perform false ⟨0,false,true⟩).allocs = 0)
      · exact (by decide : (perform true ⟨0,false,false⟩).cost ≤ 299 ∧
          (perform true ⟨0,false,false⟩).allocs = 0)
      exact (by decide : (perform true ⟨0,false,true⟩).cost ≤ 299 ∧
          (perform true ⟨0,false,true⟩).allocs = 0)
    rw [batch,Step.cost,Step.allocs,List.length_cons]
    omega

include live mp sp path nil guard in
set_option maxRecDepth 4096 in
theorem run_exec (input : InputsAt x s.heap s.reg) :
    ∃ t k, (run flip).Runs s t 38400 s.size ∧ Held s.reg t.reg ∧ Split t.heap k f ∧
      Log x tab p flip s.reg work h k := by
  have sub (d) (m : d ∈ work) : d.port ∈ sitePorts := by
    obtain ⟨i,n,a⟩ := List.mem_flatMap.mp m
    simp at a;rcases a with rfl|rfl|rfl|rfl <;> exact n
  obtain ⟨t,k,ev,regs,part,log⟩ := batch_exec live mp sp path nil guard (fun _ _ => rfl) input sub
  have go := (Step.sound _ 0 ev).1
  rw [(price flip work).2,Nat.add_zero] at go
  have cost := (price flip work).1
  rw [show work.length = 128 by decide] at cost
  refine ⟨_,_,go.mono cost le_rfl,?_,part,log⟩
  intro i m
  have a := (show ∀ i : Port, i ∈ raw ∨ i ∈ Crossing.slots ∨ i = 31 ∨ i = 46 ∨ i = 4 →
    i ≠ 1 ∧ i ≠ 2 by decide) i m
  exact regs _ a.1 a.2

theorem Log.stock {ys} (log : Log x tab p flip ws ds h g)
    (state : ArchiveState x root h ys) (graph : ViewGraph x root base old tab) :
    ArchiveState x root g ys := by
  apply state.move graph.graph
  intro i m row rd
  have key : i ∈ x.ids root := List.mem_cons.mpr (m.imp_right (List.mem_append_right _))
  exact ⟨_,(log.same _ (noIndex graph key)).trans rd,rfl,rfl,fun _ => rfl⟩

end Sweep

end DCH.Unified.Merger.SpineFront
