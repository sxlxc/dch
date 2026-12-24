module
public import DCH.Unified.Merger.DisjointCoreCreate.PairStage
public import DCH.Unified.Merger.DisjointCoreCreate.Rate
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
open Bands (both pin slot Both unwind)

def prepare : Routine R_core 10 := .seq (pin 8) buildMergedRoutine both

def prepareRate := (MergerReplace.allowance (mergeCost + (Bands.rate+Bands.rate+17) + 827)).val

theorem prepareRate_le : mergeCost + (Bands.rate+Bands.rate+17) + 827 ≤ prepareRate :=
  (MergerReplace.allowance _).property

structure Prepared (d : Directory) (I : Inputs) (f : Heap) (t : Bank)
    (x : Data) (u : Name) (h : Heap) : Prop where
  stages : ∃ s, Merged d I f s x u h ∧ Both I s t

theorem prepare_runs (d : Directory) (I : Inputs) (s : Store R_core 10) (f : Heap)
    (a b : List ℕ) (legal : I.Legal) (heap : s.heap = f) (ds : DirStored10 d f I.points)
    (left : Packet10 d f (s.reg ⟨0,by have := hregs;omega⟩) I.left a)
    (right : Packet10 d f (s.reg ⟨1,by have := hregs;omega⟩) I.right b) :
    ∃ t x u h, prepare.Runs s t (prepareRate*volume I) (prepareRate*volume I+f.keys.card) ∧
      Prepared d I f t x u h := by
  obtain ⟨y,x,u,h,one,m⟩ := buildMerged_runs d I s f a b legal heap ds left right
  have nil : slot y 4 = .nil := by
    have cur : slot y 4 = front ((x.archive false).map SiteData.addr) := m.heads 4
    rw [cur,m.bare.sites];rfl
  obtain ⟨t,two,p⟩ := Bands.both_runs legal (Bands.inputs m) nil
  have sz := one.output_size
  have n : 3*(I.left.length+I.right.length)+26 ≤ 26*volume I := by unfold volume;omega
  have pos : 1 ≤ volume I := by unfold volume;omega
  refine ⟨t,x,u,h,(Routine.seq_runs _ one two).mono ?_ ?_,⟨y,m,p⟩⟩
  · apply le_trans _ (Nat.mul_le_mul_right _ prepareRate_le)
    simp only [Nat.add_mul];omega
  apply le_trans _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ prepareRate_le) _)
  rw [Nat.add_mul];omega

theorem Prepared.unwind_runs {d : Directory} {I : Inputs} {f : Heap} {t : Bank}
    {x : Data} {u : Name} {h : Heap} (a : Prepared d I f t x u h) :
    ∃ v, unwind.Runs t v (5710*volume I) t.size ∧ Merged d I f v x u h := by
  obtain ⟨s,m,b⟩ := a.stages
  obtain ⟨v,go,hp,keep⟩ := b.unwind_runs
  refine ⟨v,go,{m with part := hp.symm ▸ m.part,heads := ?_}⟩
  intro i
  exact (keep ⟨i.val,by omega⟩ i.isLt).trans (m.heads i)

end DCH.Unified.Merger.DisjointCoreCreate
