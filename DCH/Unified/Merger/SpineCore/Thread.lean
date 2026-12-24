module
public import DCH.Unified.Merger.SpineCore.ThreadLoop
public import DCH.Unified.Merger.SpineCore.Access
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

open ArchivePath
variable {s : Mem} {x : Data} {base g h f : Heap} {root : ℕ} {tab : IncidentTable}

def load : Micro := .seqList [.read 9 4 1,.read 9 5 2,.clear 3,.const 0 6,.clear 8]
def thread : Code := .seq 8 (load.toRoutine 8) loop

theorem load_runs (cur : s.reg 9 = .ptr root) (lk : s.heap.lookup root = some (headerRow x)) :
    ∃ t, (load.toRoutine 8).Runs s t 10 s.size ∧ t.heap = s.heap ∧
      At t none (x.archive false) (x.archive true) (s.reg 0) (s.reg 9) := by
  let t := ((((s.put 1 (headerRow x 4)).put 2 (headerRow x 5)).put 3 .nil).put 6 (.scalar 0)).put 8 .nil
  have ev : load.exec s = some t := by
    simp +decide [load,Step.exec,Step.seqList,cur,lk,t,Store.put]
  exact ⟨_,(Step.sound _ _ ev).1.mono (by decide) le_rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

structure Threaded (x : Data) (root : ℕ) (g h : Heap) : Prop extends Mask g h (schedule x) where
  header : h.lookup root = some (headerRow x)
  links : SitesLinked x h
  unique : ((spine x).map SiteData.addr).Nodup
  elsewhere : ∀ i, i ∉ (spine x).map SiteData.addr → h.lookup i = g.lookup i

theorem thread_runs (live : LiveGraph x root base g tab)
    (initial : x.presentation = none) (sp : Split s.heap g f) (cur : s.reg 9 = .ptr root) :
    ∃ t h, thread.Runs s t (32*x.both.length+17) s.size ∧ Split t.heap h f ∧
      Threaded x root g h ∧ t.reg 0 = s.reg 0 ∧ t.reg 9 = s.reg 9 := by
  have hdr := Placement.header live.graph (fun _ m => List.mem_toFinset.mp m) live.placed
  obtain ⟨v,first,heap,a⟩ := load_runs cur (sp.read hdr)
  have plan := spine_plan x
  rw [Data.serial_initial initial,Data.serial_initial initial] at plan
  obtain ⟨t,run,out,mask,tape,top⟩ := loop_runs plan (feed live false) (feed live true)
    (blank _ _) (heap.symm ▸ sp : Split v.heap g f) (by simp [Site]) a
  have chains := of_log live .start
  have nd := chains.unique
  have off := root_out live.graph
  rw [both_eq] at nd off
  have un := plan.unique nd
  have mem (z) (m : z ∈ spine x) : z.addr ∈ g.keys := by
    apply Finmap.mem_keys.mpr
    apply chains.mem
    rw [both_eq]
    exact List.mem_map_of_mem (plan.sub m)
  have safe : root ∉ (spine x).map SiteData.addr := fun m => off (List.map_subset _ plan.sub m)
  refine ⟨t,_,(Routine.seq_runs 8 first run).mono ?_ (max_le le_rfl first.output_size),out,
    ⟨mask,(stitch_off safe (by simp)).trans hdr,linked un mem,un,fun _ m => stitch_off m (by simp)⟩,
    tape,top⟩
  rw [Data.both,List.length_append];omega

def linkSitesRoutine := DisjointCoreCreate.inCore thread

theorem linkSites_runs {s : Store R_core 10} (live : LiveGraph x root base g tab)
    (initial : x.presentation = none) (sp : Split s.heap g f) (cur : (small s).reg 9 = .ptr root) :
    ∃ t h, linkSitesRoutine.Runs s t (32*x.both.length+17) s.size ∧ Split t.heap h f ∧
      Threaded x root g h ∧ (small t).reg 0 = (small s).reg 0 ∧ (small t).reg 9 = .ptr root := by
  obtain ⟨y,h,run,out,data,tape,top⟩ := thread_runs (s:=small s) live initial sp cur
  obtain ⟨t,go,eq⟩ := DisjointCoreCreate.inCore_runs run
  subst y
  exact ⟨t,h,go,out,data,tape,top.trans cur⟩

end DCH.Unified.Merger.SpineCore.Init
