module
public import DCH.Unified.Merger.SpineFront.WashStep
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
open ArchivePath Crossing TaggedLane
open FingerTree24Mut (Step)
variable {x : Data} {tab : IncidentTable} {s t : State} {h g k f : Heap}
  {p v : Loc} {flip : Bool} {z : SiteData} {q : Port} {high hit : Bool}
variable {ws : Port → Word} {ds : List Visit} {d : Visit} {root : ℕ} {base old : Heap}
  (live : ViewGraph x root base old tab) (mp : p ∈ x.all)
  (sp : Split s.heap h f) (path : LaneAccess x tab p flip h)
  (nil : s.reg 0 = .nil) (guard : s.reg 4 = .ptr p.cache)
  (same : ∀ j ∈ sitePorts, s.reg j = ws j)

include live
theorem noIndex {i} (key : i ∈ x.ids root) : OffIndex x tab i :=
  fun _ m e => index_off live m (e ▸ key)

theorem Log.paths (log : Log x tab p flip ws ds h g) (a : LaneAccess x tab p flip h) :
    LaneAccess x tab p flip g := by
  intro v mv ok
  obtain ⟨⟨_,rd,key⟩,⟨_,lk,inc⟩,mem⟩ := a _ mv ok
  have off {i} (key : i ∈ laneIds x) := noIndex live
    (List.mem_cons_of_mem root (List.mem_append_left (x.both.flatMap SiteData.ids)
      (List.mem_append_left (cutKeys x) key)))
  refine ⟨⟨_,(log.same _ (off (cache_key mv))).trans rd,key⟩,
    ⟨_,(log.same _ (off (loc_key mv))).trans lk,inc⟩,?_⟩
  rw [←Finmap.mem_keys,log.keys,Finmap.mem_keys];exact mem

omit live in
theorem Entry.move (a : Entry x h z) (read : ∀ i ∈ z.ids, g.lookup i = h.lookup i) :
    Entry x g z := by
  intro high
  obtain ⟨⟨mv,lk,line⟩,_,rd,eq⟩ := a high
  refine ⟨⟨mv,(read _ ?_).trans lk,?_⟩,_,(read _ (by simp [SiteData.ids])).trans rd,eq⟩
  · cases high <;> simp [SiteData.endAt,SiteData.ids]
  intro l ml
  obtain ⟨a,b,get,src⟩ := line l ml
  refine ⟨a,b,(read _ ?_).trans get,src⟩
  change (z.endAt high).line = some l at ml
  cases high <;> simp [SiteData.endAt] at ml <;> simp [SiteData.ids,ml]

include sp
theorem Log.inputs (log : Log x tab p flip ws ds h g) (part : Split t.heap g f)
    (a : InputsAt x s.heap ws) : InputsAt x t.heap ws := by
  intro j mj
  refine (a _ mj).imp_right fun ⟨z,mz,ptr,entry⟩ => ⟨_,mz,ptr,entry.move ?_⟩
  intro i mi
  have key : i ∈ x.ids root := .tail _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨_,mz,mi⟩))
  have eq := log.same _ (noIndex live key)
  by_cases m : i ∈ h
  · obtain ⟨_,rd⟩ := Finmap.mem_iff.mp m
    exact (part.read (eq.trans rd)).trans (sp.read rd).symm
  have n : i ∉ g := by rw [←Finmap.mem_keys,log.keys,Finmap.mem_keys];exact m
  rw [sp.eq,part.eq,Finmap.lookup_union_right m,Finmap.lookup_union_right n]

include mp path nil guard same
theorem batch_exec (input : InputsAt x s.heap ws) (args : ∀ d ∈ ds, d.port ∈ sitePorts) :
    ∃ t k, (batch flip ds).exec s = some t ∧ safeRegs s t ∧ Split t.heap k f ∧
      Log x tab p flip ws ds h k := by
  induction ds with
  | nil => exact ⟨_,_,rfl,fun _ _ _ => rfl,sp,rfl,by simp [Seen]⟩
  | cons d ds ih =>
    obtain ⟨u,g,go,keep,part,log⟩ := ih (fun _ m => args _ (.tail _ m))
    have ports (j) (m : j ∈ sitePorts) : u.reg j = ws j := by
      have := ports_safe _ m
      exact (keep _ (by omega) (by omega)).trans (same _ m)
    obtain ⟨t,k,run,regs,out,record⟩ := perform_exec live mp part (log.paths live path)
      ((keep _ (by decide) (by decide)).trans nil) ((keep _ (by decide) (by decide)).trans guard)
      ports (log.inputs live sp part input) (args d List.mem_cons_self)
    exact ⟨_,_,by rw [batch,Step.exec,go];exact run,keep.trans regs,out,log.cons record⟩

end Sweep

end DCH.Unified.Merger.SpineFront
