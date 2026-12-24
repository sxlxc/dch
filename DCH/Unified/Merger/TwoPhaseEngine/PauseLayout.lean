module
public import DCH.Unified.Merger.TwoPhaseEngine.PauseRegion
public import DCH.Unified.Merger.TwoPhaseEngine.PositiveJobs
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreTwoPhase CertRefine PerturbCmp
open TieBookWrapper (Heap Split)
open scoped Classical

variable {s t : State} {base : Heap} {done : List SiteData} {y : SiteData} {w : Word}
  {S T U : Finset Point} {H : Finset Shortcut} {j : Job S T H} {js : List (Job S T H)}
  {limit k : ℕ} {x : Data} {sd : Bool} {τ : Params} {query : PayloadQuery j.state j.a j.d} {stop : PayloadPause query}

variable {bottom : Word}

theorem StackRows.move (rows : StackRows s.heap done bottom)
    (away : ∀ i ∈ done.flatMap SiteData.ids, t.heap.lookup i = s.heap.lookup i) :
    StackRows t.heap done bottom := by
  induction done with
  | nil => exact rows
  | cons z zs ih =>
    obtain ⟨⟨p,hd⟩,tail⟩ := rows
    rw [List.flatMap_cons] at away
    exact ⟨⟨p,(away _ (List.mem_append_left _ (by simp [SiteData.ids]))).trans hd⟩,
      ih tail (fun _ m => away _ (List.mem_append_right _ m))⟩

/-- A pause removes the current job, links its closed header to the previous
output head and leaves all pending siblings in their original order. -/
theorem Layout.pause_kept (pre : Layout base s (j::js) done bottom)
    (parked : Parked x sd τ (Phase.ready s w) t j w y stop) :
    Layout base t js (y::done) bottom ∧
    ∀ k ∈ (js.map Job.z).flatMap SiteData.ids, t.heap.lookup k = s.heap.lookup k := by
  obtain ⟨⟨o,part,keys⟩,nd,clean,work,_,_,head,rows⟩ := pre
  obtain ⟨bank,tail,closed,_,_,_,_,_,_,ex⟩ := parked
  obtain ⟨⟨_,_,_,_,_,_,hd,_,_⟩,rest⟩ := work
  have next : w = front ((js.map Job.z).map SiteData.addr) := by
    obtain ⟨_,_,_,_,_,_,_,_,read,_⟩ := ex
    exact congrArg (fun r : TieBookWrapper.Row => r 9) (Option.some.inj (read.symm.trans hd))
  have old := Region.of_split part keys nd
  simp only [footprint,List.map_cons,List.cons_append,List.flatMap_cons,List.flatMap_append] at old
  obtain ⟨new,addr,⟨p,link⟩,other⟩ := ex.region old
  refine ⟨?_,fun _ m => other _ (List.mem_append_left _ m)⟩
  have feed : saved (Phase.ready s w) (arg 3) = saved s (arg 3) := by
    simp (disch := apply Fusion.slots_ne; decide) only [Fusion.reg_saved,Phase.ready,Store.put,Function.update_of_ne]
  rw [feed,head] at link
  have live : Region t.heap base (footprint js (y::done)) := by
    rw [footprint,List.flatMap_append,List.flatMap_cons]
    exact new.swap
  have same : ∀ i ∈ done.flatMap SiteData.ids, t.heap.lookup i = s.heap.lookup i :=
    fun _ m => other _ (List.mem_append_right _ m)
  refine ⟨live.split,live.unique,?_,Phase.worklist_move rest ?_,tail.trans next,?_,?_,
    ⟨p,link⟩,rows.move same⟩
  · intro z mz
    rcases List.mem_cons.mp mz with rfl|m
    · exact closed
    exact (clean z m).move (fun i mi => same _ (List.mem_flatMap.mpr ⟨_,m,mi⟩))
  · exact fun _ m _ rd => (other _ (List.mem_append_left _ m)).trans rd
  · rw [bank,Function.update_of_ne (by decide : arg 9 ≠ arg 3)]
    exact Function.update_self ..
  rw [bank,Function.update_self,←addr,stackHead_cons]

theorem Layout.pause (pre : Layout base s (j::js) done bottom)
    (parked : Parked x sd τ (Phase.ready s w) t j w y stop) :
    Layout base t js (y::done) bottom :=
  (pre.pause_kept parked).1

theorem Parked.preserve (pre : Layout base s (j::js) done) (positive : Positive U (j::js))
    (cap : j.cap s ≤ limit) (run : popProbe.Runs s t (k+64) (j.cap s))
    (parked : Parked x sd τ (Phase.ready s w) t j w y stop) :
    Layout base t js (y::done) ∧ t.size ≤ limit ∧ Positive U js :=
  ⟨pre.pause parked,run.output_size.trans cap,fun _ m => positive _ (.tail _ m)⟩

end DCH.Unified.Merger.TwoPhaseEngine.Refine
