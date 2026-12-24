module
public import DCH.Unified.Merger.DisjointCoreCreate.MarkBuild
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

/-- Build the padded lanes, search nodes, visible hull, and permanent shortcut lists. -/
def buildCutGraph : Routine R_core 10 :=
  .seq (Bands.pin 8) buildMergedRoutine Cuts.both

def cutGraphRate := (MergerReplace.allowance (mergeCost+Cuts.bothRate+859)).val

theorem cutGraphRate_le : mergeCost+Cuts.bothRate+859 ≤ cutGraphRate :=
  (MergerReplace.allowance _).property

structure CutGraph (d : Directory) (I : Inputs) (f : Heap) (t : Bank)
    (x : Data) (u : Name) (h : Heap) : Prop where
  layout : ∃ s, Merged d I f s x u h ∧ Cuts.Built s t x I ∧ Cuts.Materialized s t x I

theorem buildCutGraph_runs (d : Directory) (I : Inputs) (s : Store R_core 10) (f : Heap)
    (a b : List ℕ) (legal : I.Legal) (heap : s.heap = f) (ds : DirStored10 d f I.points)
    (left : Packet10 d f (s.reg ⟨0,by have := hregs;omega⟩) I.left a)
    (right : Packet10 d f (s.reg ⟨1,by have := hregs;omega⟩) I.right b) :
    ∃ t x u h, buildCutGraph.Runs s t (cutGraphRate*volume I) (cutGraphRate*volume I+f.keys.card) ∧
      CutGraph d I f t x u h := by
  obtain ⟨y,x,u,h,one,m⟩ := buildMerged_runs d I s f a b legal heap ds left right
  obtain ⟨t,two,p⟩ := Cuts.both_runs m
  have sz := one.output_size
  have n : 3*(I.left.length+I.right.length)+26 ≤ 26*volume I := by unfold volume;omega
  have pos : 1 ≤ volume I := by unfold volume;omega
  have bound := Nat.mul_le_mul_right (volume I) cutGraphRate_le
  simp only [Nat.add_mul] at bound
  exact ⟨t,x,u,h,(Routine.seq_runs _ one two).mono (by omega) (by omega),
    ⟨y,m,p,p.materialized m⟩⟩

theorem CutGraph.retire_runs {d : Directory} {I : Inputs} {f : Heap} {t : Bank}
    {x : Data} {u : Name} {h : Heap} (a : CutGraph d I f t x u h) :
    ∃ v, Cuts.retire.Runs t v (864*volume I+81) t.size ∧ TieBookWrapper.Split v.heap h f ∧
      Assembled x h ∧ Bases d I x h := by
  obtain ⟨_,m,cp,_⟩ := a.layout
  obtain ⟨v,go,hp,_⟩ := cp.retire_runs
  exact ⟨v,go,hp.symm ▸ m.part,m.body,m.bases⟩

end DCH.Unified.Merger.DisjointCoreCreate
