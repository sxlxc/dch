module
public import DCH.Unified.Merger.DisjointCore.Sources
public import DCH.Unified.Merger.DisjointCore.Crossing
public import DCH.Unified.Merger.DisjointCore.Pricing
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (volume)
open PerturbCmp Filter InitLane

def buildSourcesRoutine : Routine R_core 10 := InitLane.both.bank spare

def wide (s : Store R_core 10) := s.base (R:=35) (K:=spare)

structure Sources (d : Directory) (I : Inputs) (f : Heap) (t : Store R_core 10) : Prop where
  parts : ∃ m, Indexed d I false f m ((wide t).reg 17) ((wide t).reg 18) ∧
      Indexed d I true m t.heap ((wide t).reg 0) ((wide t).reg 10)
  directory : DirStored10 d t.heap I.points
  geometry : ∀ᶠ p in levels, let J := painted p I ∅
    TieBookWrapper.Padded I J ∧ TiledSeed J (404*(9+I.left.length+I.right.length)) ∧
    (CertRefine.PerturbBridge.hull I).map (TaggedPoint.eval p) = J.visible ∧
    (initialBridges J.left J.right).1 ≠ []

theorem buildSources_runs (d : Directory) (I : Inputs) (s : Store R_core 10) (f : Heap)
    (a b : List ℕ) (legal : I.Legal) (heap : s.heap = f) (dir : DirStored10 d f I.points)
    (left : Packet10 d f (s.reg ⟨0,by have := hregs;omega⟩) I.left a)
    (right : Packet10 d f (s.reg ⟨1,by have := hregs;omega⟩) I.right b) :
    ∃ t, buildSourcesRoutine.Runs s t (87*(I.left.length+I.right.length)+737)
      (f.keys.card+3*(I.left.length+I.right.length)+26) ∧ Sources d I f t := by
  subst f
  obtain ⟨t,m,run,l,r⟩ := both_runs d I (wide s) a b dir left right
  have call := InitLane.both.bank_runs (s.extra (R:=35) (K:=spare)) run
  have eq : (wide s).extend (s.extra (R:=35) (K:=spare)) = s := Store.extend_base s
  rw [eq] at call
  refine ⟨_,call,⟨⟨m,?_,?_⟩,dir_keep r.keep (dir_keep l.keep dir),?_⟩⟩
  · unfold wide;rw [Store.base_extend];exact l
  · unfold wide;rw [Store.base_extend];exact r
  filter_upwards [seed_geometry I legal,seed_tiling legal] with p geom tiling
  exact ⟨geom.1,tiling,geom.2.2.1,geom.2.2.2.2⟩

end DCH.Unified.Merger.DisjointCore
