module
public import DCH.Unified.Merger.DisjointCoreCreate.Return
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
open TieBookWrapper (Name values Returned volume visibleSize)
open Filter

/-- Materialize the unarchived graph and its public report. -/
def createHullRoutine : Routine R_core 10 :=
  .seq (Bridge.slot 8) buildMergedRoutine finishCoreRoutine

def hullRate := mergeCost + 76

structure HullReport (d : Directory) (r : ℕ) (I : Inputs) (u : Name) (h : Heap) : Prop where
  layout : ∃ x, Mounted d I x u r h ∧ Bare x ∧
    (∀ b, (x.lane b).map Loc.point = source I ∅ b) ∧
    x.hull.map Loc.point = hull I ∧ mixed x.hull ≠ [] ∧
    (∀ p q, (p,q) ∈ mixed x.hull → ∃ a u v b, Bridge.Partner x p q a u v b) ∧
    ∀ᶠ t in levels, let J := painted t I ∅
      Bridge.Projection x I J t ∧ x.hull.map (Loc.eval t) = J.visible ∧
      TiledSeed J (404*(9+I.left.length+I.right.length))

theorem createHull_runs (d : Directory) (I : Inputs) (s : Store R_core 10) (f : Heap)
    (a b : List ℕ) (legal : I.Legal) (heap : s.heap = f) (ds : DirStored10 d f I.points)
    (left : Packet10 d f (s.reg ⟨0,by have := hregs;omega⟩) I.left a)
    (right : Packet10 d f (s.reg ⟨1,by have := hregs;omega⟩) I.right b) :
    ∃ t r u h, createHullRoutine.Runs s t (hullRate*volume I) (hullRate*volume I+f.keys.card) ∧
      t.reg ⟨9,by have := hregs;omega⟩ = .ptr r ∧ HullReport d r I u h ∧
      Returned (values d I ∅ u) t.heap h f (t.reg ⟨0,by have := hregs;omega⟩) I.visible ∧
      h.keys.card = 3*(I.left.length+I.right.length)+25 := by
  obtain ⟨v,x,u,g,one,m⟩ := buildMerged_runs d I s f a b legal heap ds left right
  obtain ⟨t,r,h,two,ptr,graph,out⟩ := publishMerged_runs m ds
  have sz := one.output_size
  have len := visibleSize I
  refine ⟨t,r,u,h,(Routine.seq_runs (Bridge.slot 8) one two).mono ?_ ?_,ptr,
    ⟨x,graph,m.bare,m.sources,m.symbolic,m.has_bridge,fun _ _ e => Bridge.partners m e,?_⟩,
    out,graph.size m.bare m.sources⟩
  · rw [hullRate,Nat.add_mul];unfold volume;omega
  · rw [hullRate,Nat.add_mul];unfold volume;omega
  filter_upwards [Bridge.projection m,m.geometry] with t proj geo
  exact ⟨proj,geo.2.2.2.1,geo.2.1⟩

theorem releaseHull_runs {d : Directory} {r : ℕ} {I : Inputs} {u : Name} {h f : Heap}
    {s : Store R_core 10} (cur : s.reg ⟨9,by have := hregs;omega⟩ = .ptr r)
    (rep : HullReport d r I u h)
    (out : Returned (values d I ∅ u) s.heap h f (s.reg ⟨0,by have := hregs;omega⟩) I.visible) :
    ∃ t, discard.Runs s t (7*I.visible.length+4+(core.rate+2)*(1+h.keys.card)) s.size ∧
      t.heap = f := by
  obtain ⟨_,m,_⟩ := rep.layout
  exact discard_runs m.graph cur out

end DCH.Unified.Merger.DisjointCoreCreate
