module
public import DCH.Unified.Merger.PhysMergerStep.Singleton
public import DCH.Unified.Merger.PhysMergerStep.Obstruction
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerStep
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open Overlay Historical DisjointCoreTwoPhase Filter
open DisjointCoreWindow.History (Guarded)

open DCH.JoinDelete.Physical (Directory)
open Opening SideQueue

/-- A singleton core with fixed-tip shortcuts admits a legal deletion that forces a reverse band
with a missing payload and a surviving invalid boundary descriptor. -/
theorem reachable_obstruction (p : Point)
    (fixed : ∀ {d r k u h}, CoreRep d r (single p) ∅ u k h → ChordInput r h true) :
    ∃ (d : Directory) (r k : ℕ) (u : Name) (h f : Heap) (s : Mem),
      CoreRep d r (single p) ∅ u k h ∧
      PerturbedEdit (single p) ∅ true p [] ⟨[],[]⟩ ∅ false ∧
      Split s.heap h f ∧ (mainBank s).reg 0 = .ptr (u p) ∧ (mainBank s).reg 9 = .ptr r ∧
      DirStored10 d f (single p).points ∧ Supplied d f ((mainBank s).reg 1) false [] ∧
      ∃ t work v q mid x data a lo hi zs ys u' m gone,
        (frontWindowRoutine false).Runs s t work (C_core * volume (single p) + 13 + f.keys.card) ∧
        Scanned r (single p) ⟨[],[]⟩ ∅ ∅ true false p [] u u' f x data a lo hi zs ys v q mid t m gone ∧
        ∀ᶠ τ in levels, MissingPayload τ (single p) ⟨[],[]⟩ ∅ ∅ p ys ∧
          StaleExterior τ ⟨[],[]⟩ ∅ data t a.pivot ∧
          ¬ Nonempty (Opening.Alignment τ (single p) ⟨[],[]⟩ ∅ ∅ false p [] false data mid
            (side zs false)) := by
  obtain ⟨d,r,k,u,h,f,s,rep,sp,cur,root,dir,input⟩ := single_call p
  have edit := single_delete p
  obtain ⟨t,w,v,q,mid,x,data,a,lo,hi,zs,ys,u',m,gone,run,out,_⟩ :=
    frontWindowRoutine_physical rep (fixed rep) edit sp cur root dir input
  refine ⟨d,r,k,u,h,f,s,rep,edit,sp,cur,root,dir,input,
    t,w,v,q,mid,x,data,a,lo,hi,zs,ys,u',m,gone,run,out,?_⟩
  filter_upwards [first_right (tail:=[]) out edit rfl] with τ result
  exact ⟨result.1,result.2,result.1.no_alignment out.batch⟩

end DCH.Unified.Merger.PhysMergerStep
