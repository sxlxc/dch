module
public import DCH.Unified.Merger.DisjointCoreCreate.BuildCells
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (volume Name)

open TieBookWrapper (Returned values)

def createCutHull : Routine R_core 10 := .seq (Bands.pin 8) buildMarked finishCoreRoutine

def cutHullRate := markedRate+76

/-- The mounted graph with permanent cut lists and exact shortcut ownership. -/
structure CutReport (d : Directory) (r : ℕ) (I : Inputs) (u : Name) (h : Heap) : Prop where
  graph : ∃ y, Mounted d I y u r h ∧
    (∀ b, (y.lane b).map Loc.point = source I ∅ b) ∧ y.hull.map Loc.point = hull I ∧
    (∀ b, (y.cuts b).map Cut.symbolic = cutPlan I b) ∧
    (∀ b, (y.cuts b).length ≤ (y.lane b).length) ∧
    (∀ b, Cuts.Marked y b) ∧
    ∀ᶠ p in levels, ∀ b, CutFacts y (painted p I ∅) p b ∧
      ∀ v ∈ y.lane b, ∀ c ∈ y.cuts b, v.shortcut = some c.addr ↔
        ∃ k, c.symbolic.evalOption p = some k ∧ k.height (v.eval p).1 < (v.eval p).2

theorem createCutHull_runs (d : Directory) (I : Inputs) (s : Store R_core 10) (f : Heap)
    (a b : List ℕ) (legal : I.Legal) (heap : s.heap = f) (ds : DirStored10 d f I.points)
    (left : Packet10 d f (s.reg ⟨0,by have := hregs;omega⟩) I.left a)
    (right : Packet10 d f (s.reg ⟨1,by have := hregs;omega⟩) I.right b) :
    ∃ t r u h, createCutHull.Runs s t (cutHullRate*volume I) (cutHullRate*volume I+f.keys.card) ∧
      t.reg ⟨9,by have := hregs;omega⟩ = .ptr r ∧ CutReport d r I u h ∧
      Returned (values d I ∅ u) t.heap h f (t.reg ⟨0,by have := hregs;omega⟩) I.visible := by
  obtain ⟨y,x,u,h,one,g⟩ := buildMarked_runs d I s f a b legal heap ds left right
  obtain ⟨t,r,k,two,ptr,rep,out⟩ := g.publish ds
  have sz := one.output_size
  have len := TieBookWrapper.visibleSize I
  have pos : I.visible.length+1 ≤ volume I := by unfold volume;omega
  refine ⟨t,r,u,k,(Routine.seq_runs _ one two).mono ?_ ?_,ptr,⟨x,rep,g.sources,g.sym,g.cuts,
    cut_count legal g.sources g.cuts,g.marks,g.owners⟩,out⟩
  · rw [cutHullRate,Nat.add_mul];omega
  rw [cutHullRate,Nat.add_mul];omega

theorem releaseCutHull_runs {d : Directory} {r : ℕ} {I : Inputs} {u : Name} {h f : Heap}
    {s : Store R_core 10} (cur : s.reg ⟨9,by have := hregs;omega⟩ = .ptr r)
    (rep : CutReport d r I u h)
    (out : Returned (values d I ∅ u) s.heap h f (s.reg ⟨0,by have := hregs;omega⟩) I.visible) :
    ∃ t, discard.Runs s t (7*I.visible.length+4+(core.rate+2)*(1+h.keys.card)) s.size ∧
      t.heap = f := by
  obtain ⟨_,m,_⟩ := rep.graph
  exact discard_runs m.graph cur out

end DCH.Unified.Merger.DisjointCoreCreate
