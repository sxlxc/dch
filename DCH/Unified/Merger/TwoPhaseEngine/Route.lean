module
public import DCH.Unified.Merger.TwoPhaseEngine.LocalRows
import DCH.Machine.Call
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : StageSource r I J K G b flip p xs f}


open SideQueue Opening DCH.Unified.JoinDelete

def routeStart (e : EngineInput τ scan) : Opening.Mem :=
  ⟨fun i => if i = win 1 then (low e.state).reg 1 else .nil,e.state.heap⟩

private theorem route_extra {s t : Opening.Mem} {u : ArchivePath.State}
    (ev : SideQueue.start.exec (windowBank s) = some u)
    (run : SideQueue.routine.Runs s t 1960 s.size) :
    ∀ i : Fin R_win, 124 ≤ i.val → t.reg i = s.reg i := by
  intro i hi
  have go := (SideQueue.start.toRoutine 8).bank_runs s.extra (FingerTree24Mut.Step.sound _ _ ev).1
  rw [show (windowBank s).extend s.extra = s from Store.extend_base _] at go
  obtain ⟨x,left,one,_⟩ := run.call
  obtain ⟨y,right,two,_⟩ := go.call
  rw [left.symm.trans ((congrArg SideQueue.routine.memory (one.unique two).1).trans right)]
  let j : Fin spare := ⟨i.val - 124, by have := i.isLt; unfold R_win at *; omega⟩
  have eq : i = Fin.natAdd 124 j := Fin.ext (by simp [j]; omega)
  rw [eq]
  simp [Store.extend,Store.extra]

theorem EngineInput.routed_live (e : EngineInput τ scan) {g : Heap}
    (log : Rewired e.state.heap g e.sites) (d : Bool) :
    ∀ z ∈ side e.sites d, z.owner = none ∧ CutList.ClosedSite scan.x g z := by
  have sub : e.sites ⊆ scan.x.both := by
    intro z m
    rcases List.mem_append.mp ((collect e.rows).subset m) with hit|hit <;>
      exact both_mem (e.toSlab.archive hit).1
  intro z m
  obtain ⟨w,mw,_,rfl⟩ := mem_side.mp m
  have cl := e.toSlab.move_site (h:=g) (sub mw) (e.live w mw).2
    (fun i off => log.away i (fun hit => off (List.map_subset _ sub hit)))
  exact ⟨(e.live w mw).1,cl.closed,cl.length,cl.tree,cl.stored,cl.lo,cl.hi⟩

theorem EngineInput.route (e : EngineInput τ scan) :
    ∃ t, SideQueue.routine.Runs (routeStart e) t 1960 (routeStart e).size ∧
      Rewired e.state.heap t.heap e.sites ∧
      (∀ d, t.reg (win (SideQueue.head d)) = front ((side e.sites d).map SiteData.addr)) ∧
      (∀ d, Queue t.heap d (side e.sites d)) ∧
      (∀ i, 124 ≤ i.val → t.reg i = .nil) := by
  let zs := e.sites
  have nd := e.toSlab.unique
  have ptr : (routeStart e).reg (win 1) = front (zs.map SiteData.addr) := by
    simp [routeStart,e.head,zs]
  have small : zs.length ≤ 32 := by
    simpa [zs,Slab.sites] using e.small.trans (show 24 ≤ 32 by decide)
  have part : Split (routeStart e).heap e.state.heap ∅ :=
    ⟨Finmap.union_empty.symm,rows_disjoint_comm (TieBookWrapper.emptySep _)⟩
  obtain ⟨t,g,run,sp,out⟩ := SideQueue.routine_runs part (blank_iff.mpr e.queue)
    ((Cursor.subkeys _).nodup nd) small ptr
  have hp := sp.eq.trans Finmap.union_empty
  have log : Rewired e.state.heap t.heap e.sites := hp.symm ▸ out.rewired e.queue
  refine ⟨_,run,log,out.heads,?_,?_⟩
  swap
  · intro i hi
    let s := routeStart e
    let v := windowBank s
    let u := (((v.put (SideQueue.slot 32) (v.reg 1)).put 0 .nil).put 1 .nil).put 2 .nil
    obtain ⟨z,_,ev,_⟩ := SideQueue.batch_exec (s:=u) part (blank_iff.mpr e.queue)
      ((Cursor.subkeys _).nodup nd) small le_rfl rfl (fun d => by cases d <;> rfl) ptr
    rw [route_extra (show SideQueue.start.exec (windowBank s) = some z from ev) run i hi]
    have ne : i ≠ win 1 := fun eq => (show ¬124 ≤ (win 1).val by decide) (eq ▸ hi)
    exact ite_eq_right ne
  intro d
  have uniq : ((side zs false ++ side zs true).flatMap SiteData.ids).Nodup := by
    rw [((side_perm zs).flatMap_right SiteData.ids).nodup_iff,List.flatMap_map]
    exact nd
  rw [List.flatMap_append] at uniq
  have both := List.nodup_append.mp uniq
  refine ⟨log.newRows d,by cases d; exact both.1; exact both.2.1,?_⟩
  intro z m
  obtain ⟨pol,used⟩ := uniform m
  have cl := (e.routed_live log d z m).2
  exact ⟨pol,cl.closed,used,cl.stored,cl.tree⟩

theorem route_order {b : Bool} {rows : List (Bool × SiteData)}
    (pol : ∀ dz ∈ rows, dz.2.polarity = if dz.1 then b else !b) (d : Bool) :
    side (rows.map Prod.snd) (if d then b else !b) = (stream d rows).map reset := by
  induction rows with
  | nil => rfl
  | cons z zs ih =>
    have hz := pol z List.mem_cons_self
    specialize ih (fun y m => pol y (.tail _ m))
    obtain ⟨tag,y⟩ := z
    cases b <;> cases d <;> cases tag <;> simp [side,stream] at hz ih ⊢ <;> simp [hz,ih]

theorem Slab.route_order (a : Slab τ scan) (d : Bool) :
    side a.sites (if d then b else !b) = (stream d a.rows).map reset := by
  apply TwoPhaseEngine.route_order
  rintro ⟨e,z⟩ m
  exact (a.archive (d:=e) (z:=z)
    (List.mem_map.mpr ⟨(e,z),List.mem_filter.mpr ⟨m,by simp⟩,rfl⟩)).2.2


end DCH.Unified.Merger.TwoPhaseEngine
