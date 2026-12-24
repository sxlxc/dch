module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.FusionRows
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

variable {side : Bool}

theorem Clean.mono {h f : Heap} {z : SiteData} (c : Clean h z) (sub : Seed.Contains h f) :
    Clean f z := by
  obtain ⟨p,q,lk⟩ := c.header
  exact ⟨⟨p,q,sub _ _ lk⟩,sub _ _ c.low,sub _ _ c.high,fun l m => sub _ _ (c.lines l m),
    fun _ _ rd => sub _ _ (c.tree _ _ rd),c.suspended⟩

namespace Fusion

variable {f g : Heap} {js : List Job} {xs ys : List SiteData} {a b : Word}

theorem Made.rows (built : Made side f a b js g xs ys)
    (bounds : ∀ j ∈ js, Job.endpoints j f) :
    Seed.Contains f g ∧ (∀ x ∈ xs, Clean g x) ∧ (∀ y ∈ ys, ReverseTree side g y) ∧
      ∀ tail, Worklist f tail → b = front (tail.map SiteData.addr) →
        Worklist g (ys.reverse ++ tail) := by
  induction built with
  | nil => exact ⟨fun _ _ h => h,by simp,by simp,fun _ h _ => h⟩
  | @cons f a b j js x y g xs ys res _ ih =>
    have frontRows := bounds j List.mem_cons_self
    obtain ⟨sub,left,right,work⟩ := ih fun k m =>
      Job.endpoints_mono (bounds k (.tail _ m)) res.contains
    refine ⟨fun _ _ lk => sub _ _ (res.contains _ _ lk),?_,?_,?_⟩
    · intro z m
      rcases List.mem_cons.mp m with rfl|m
      · exact (res.forward_clean frontRows).mono sub
      exact left z m
    · intro z m
      rcases List.mem_cons.mp m with rfl|m
      · exact res.reverse.mono sub
      exact right z m
    intro tail rows eq
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact work _ (res.enqueue frontRows rows eq) rfl

theorem preserved_candidates (side : Bool) (v : State) : Preserved v (candidates side v) := by
  intro i hi
  unfold Protected at hi
  simp (disch := first | exact apart _ _ | apply slots_ne; simp only [arg,Fin.val_castLE]; omega)
    only [reg_saved,candidates,Store.put,Function.update_of_ne]

end Fusion

open Engine Fusion
variable {v u : State} {a : Phase.Queue} {f : Heap} {js : List Fusion.Job}
    {xs ys : List SiteData} {w peak : ℕ}

theorem Engine.TapeAt.preserved (layout : TapeAt u a f js)
    (run : (fuseAllRoutine side).Runs u v w peak) : Preserved u (candidates side v) := by
  obtain ⟨h,tape,split⟩ := layout.rows
  obtain ⟨t,_,_,_,other,_,_,_,_,_,_,_,keep,_⟩ := fuseAllRoutine_runs side tape split layout.paths
  obtain ⟨_,hv,x,_⟩ := run.call
  obtain ⟨_,ht,y,_⟩ := other.call
  have eq := hv.symm.trans ((congrArg (fuseAllRoutine side).memory (x.unique y).1).trans ht)
  rw [eq]
  exact keep.trans (preserved_candidates side _)

/-- The saved reverse worklist uses the concrete links written by the fusion
loop. The forward headers have no transient fields left to clear. -/
theorem Engine.Fused.rows (built : Fused side v f js xs ys)
    (bounds : ∀ j ∈ js, Job.endpoints j f) :
    let t := candidates side v
    t.reg (port 0) = front (ys.reverse.map SiteData.addr) ∧
    saved t (arg 3) = .nil ∧ saved t (arg 9) = .nil ∧
    Worklist t.heap ys.reverse ∧ (∀ y ∈ ys.reverse, ReverseTree side t.heap y) ∧
    (∀ x ∈ xs.reverse, Clean t.heap x) ∧ Seed.Contains f t.heap := by
  obtain ⟨sub,l,r,work⟩ := built.cells.rows bounds
  refine ⟨?_,?_,?_,?_,fun y m => r y (List.mem_reverse.mp m),
    fun x m => l x (List.mem_reverse.mp m),sub⟩
  · simp only [candidates,Store.put,Function.update_of_ne (Fusion.separate _ _),
      Function.update_self,built.worklist]
  · simp (disch := apply slots_ne; decide) only
      [reg_saved,candidates,Store.put,Function.update_of_ne,Function.update_self]
  · simp (disch := first | exact apart _ _ | exact slots_ne (by decide)) only
      [reg_saved,candidates,Store.put,Function.update_of_ne]
    exact built.zero
  change Worklist v.heap ys.reverse
  simpa using work [] trivial rfl

end DCH.Unified.Merger.DisjointCoreTwoPhase
