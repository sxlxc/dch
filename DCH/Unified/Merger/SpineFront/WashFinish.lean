module
public import DCH.Unified.Merger.SpineFront.WashLog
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

include live mp sp path nil guard same
theorem finish_exec (mv : v ∈ x.all) (cache : s.reg 2 = .ptr v.cache)
    (touch : ∀ i, Touch x tab p flip ws d i ↔ active p flip v ∧ i = (tab v).addr) :
    ∃ t k, (finish flip).exec s = some t ∧ safeRegs s t ∧ Split t.heap k f ∧
      Log x tab p flip ws [d] h k := by
  by_cases ok : active p flip v
  · obtain ⟨⟨_,lk,link⟩,⟨_,rd,idx⟩,mem⟩ := path _ mv ok
    obtain ⟨_,rec_⟩ := Finmap.mem_iff.mp mem
    let y := (s.put 2 (.ptr v.addr)).put 2 (.ptr (tab v).addr)
    obtain ⟨t,k,run,part,read,away,regs,keys⟩ :=
      scrubFields_exec (s:=y) sp rfl rec_ (siteFields false)
    have saved : safeRegs s y := fun i _ n => by simp [y,Store.put,n]
    have eq : sitePorts.map y.reg = sitePorts.map ws := by
      apply List.map_congr_left
      intro i m
      have := ports_safe i m
      exact (saved _ (by omega) (by omega)).trans (same _ m)
    rw [eq] at read
    refine ⟨t,k,?_,fun i l r => (regs i l).trans (saved i l r),part,keys,?_⟩
    · have go : (Step.seq (.read 2 6 2) (.seq (.read 2 6 2)
          (scrubFields (siteFields false)))).exec s = some t := by
        simp +decide [Step.exec,cache,sp.read lk,link,Store.put,sp.read rd,idx]
        simpa [y,Store.put] using run
      cases flip
      · have ne := ((live.graph.separate mv mp).2 (ok.resolve_left (by decide))).2
        simp only [finish,Step.exec,cache,nil,guard,reduceCtorEq,ite_false,Word.ptr.injEq,ne]
        simpa only [Step.exec,cache] using go
      simpa only [finish,Step.exec,cache,nil,reduceCtorEq,ite_false,ite_true] using go
    intro i r lk'
    simp only [Seen,List.mem_singleton,exists_eq_left,touch,ok,true_and]
    split
    next e =>
      subst i
      obtain rfl := Option.some.inj (lk'.symm.trans rec_)
      exact read
    next ne => exact (away _ ne).trans lk'
  refine ⟨s,h,?_,fun _ _ _ => rfl,sp,Log.skip (by simp [touch,ok])⟩
  simp [active] at ok
  obtain ⟨rfl,rfl⟩ := ok
  simp [finish,Step.exec,cache,nil,guard]

end Sweep

end DCH.Unified.Merger.SpineFront
