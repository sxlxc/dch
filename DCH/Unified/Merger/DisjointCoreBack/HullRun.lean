module
public import DCH.Unified.Merger.DisjointCoreBack.Publish
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row Mem Micro Split)
open FingerTree24Mut (Step)
open MergerBands
open scoped Classical

def Delivery (flip : Bool) (v : TieBookWrapper.Data) (ps : List Point)
    (heap core f : Heap) (w : Word) :=
  if flip then Split heap core f ∧ w = front (Hull.ids v ps)
  else TieBookWrapper.Returned v heap core f w ps

def spliceHullAndEmitRoutine (flip : Bool) := Banks.join Hull.traverse (Hull.finish flip) 8
def hullArgs (z : Hull.Window) (zs : List Job) := (Banks.store (z.walk zs) z.regs ∅).reg

structure HullInput (flip : Bool) (x : Data) (j : Bypasses) (z : Hull.Window)
    (zs : List Job) (v : TieBookWrapper.Data) (ps : List Point) (H h f : Heap) : Prop where
  route : Hull.Route x h z.pre zs z.post (z.edges v ps)
  tracks : Tracks x j h
  tape : ∃ g, Split H h g ∧ Hull.Boxes f g zs
  ready : Hull.Ready z v ps h
  one : flip = true → ps.length = 1

theorem spliceHullAndEmitRoutine_runs {flip x j z zs v ps H h f}
    (a : HullInput flip x j z zs v ps H h f) :
    ∃ t, (spliceHullAndEmitRoutine flip).Runs ⟨hullArgs z zs,H⟩ t
      (22*zs.length+39*ps.length+29) (H.keys.card+ps.length) ∧
      t.reg (Banks.right 16 16 9) = .ptr z.root ∧
      Delivery flip v ps t.heap (z.heap v ps h) f (t.reg (Banks.right 16 16 0)) ∧
      ∀ e ∈ z.edges v ps, Hull.Field (z.heap v ps h) e.1 9 (.ptr e.2) ∧
        Hull.Field (z.heap v ps h) e.2 8 (.ptr e.1) := by
  obtain ⟨g,sp,tape⟩ := a.tape
  obtain ⟨u,go,part,_⟩ := Hull.traverse_runs (s:=⟨z.walk zs,H⟩) a.route a.tracks sp tape
    rfl rfl rfl rfl
  obtain ⟨t,run,root,out⟩ := Hull.finish_runs flip a.ready part a.one
  have sz : u.heap.keys.card ≤ H.keys.card := go.output_size
  have len : (z.edges v ps).length = ps.length+1 := by
    simpa [Hull.Window.edges,Hull.ids] using congrArg List.length (Hull.ends z.pre z.post (Hull.ids v ps)).1
  refine ⟨_,(Banks.runs 8 go run).mono (by omega)
    (max_le (Nat.le_add_right ..) (Nat.add_le_add_right sz _)),?_,?_,fun _ m => a.ready.links m⟩
  · rw [Banks.right_reg];exact root
  rw [Banks.right_reg];exact out

end DCH.Unified.Merger.DisjointCoreBack
