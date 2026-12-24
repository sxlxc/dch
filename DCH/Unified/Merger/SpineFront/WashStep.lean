module
public import DCH.Unified.Merger.SpineFront.WashFinish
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

def InputsAt (x : Data) (h : Heap) (ws : Port → Word) :=
  ∀ q ∈ sitePorts, ws q = .nil ∨ ∃ z ∈ x.both, ws q = .ptr z.addr ∧ Entry x h z

include live mp sp path nil guard same
theorem perform_exec (input : InputsAt x s.heap ws) (m : d.port ∈ sitePorts) :
    ∃ t k, (perform flip d).exec s = some t ∧ safeRegs s t ∧ Split t.heap k f ∧
      Log x tab p flip ws [d] h k := by
  rcases input _ m with none|⟨z,mz,start,entry⟩
  · refine ⟨s.put 2 .nil,h,?_,fun _ _ ne => Function.update_of_ne ne ..,sp,
      Log.skip (by simp [Touch,none])⟩
    simp +decide [perform,Step.exec,probe,same _ m,none,nil,finish,Store.put]
  obtain ⟨u,go,hp,keep,ptr,sub⟩ := probe_exec nil ((same _ m).trans start) entry d.high d.hit
  have eq (i) : Touch x tab p flip ws d i ↔
      ∃ v ∈ chosen (z.endAt d.high) d.hit, active p flip v ∧ v ∈ x.all ∧ i = (tab v).addr := by
    refine ⟨?_,fun hit => ⟨_,mz,start,hit⟩⟩
    rintro ⟨y,my,e,hit⟩
    have nd := ArchivePath.unique live.graph
    rw [both_eq] at nd
    obtain rfl := List.inj_on_of_nodup_map nd my mz (Word.ptr.inj (e.symm.trans start))
    exact hit
  have zero := (keep _ (by decide) (by decide)).trans nil
  rw [perform,Step.exec,go,Option.bind_some]
  cases e : chosen (z.endAt d.high) d.hit with
  | none =>
    rw [e] at ptr
    refine ⟨u,h,?_,keep,hp.symm ▸ sp,Log.skip (by simp [eq,e])⟩
    simp [finish,Step.exec,ptr,fetched,optPtr,zero]
  | some v =>
    rw [e] at ptr
    have mv := sub v e
    have ports (j) (n : j ∈ sitePorts) : u.reg j = ws j := by
      have := ports_safe _ n
      exact (keep _ (by omega) (by omega)).trans (same _ n)
    obtain ⟨t,k,run,regs,part,log⟩ := finish_exec (s:=u) (d:=d) live mp (hp.symm ▸ sp)
      path zero ((keep _ (by decide) (by decide)).trans guard) ports mv ptr (by simp [eq,e,mv])
    exact ⟨_,_,run,keep.trans regs,part,log⟩

end Sweep

end DCH.Unified.Merger.SpineFront
