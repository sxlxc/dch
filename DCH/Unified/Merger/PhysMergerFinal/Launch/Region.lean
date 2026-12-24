module
public import DCH.Unified.Merger.PhysMergerFinal.Launch.Sweep
public import DCH.Unified.Merger.TwoPhaseEngine.Region
import Mathlib.Tactic

/-! The queue owns precisely its current identifiers. The column tree, both lanes and the caller heap form the unchanged frame. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Launch
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open TwoPhaseEngine.Contact
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z : SiteData}
  {back wall : Bool} {q : Exact.Query} {s : State} {τ : Params}

open Probe (TableWidth TableMem Count pos)
open FrontWire (Source Load)
variable {i : Fin 24} {r d : Report} {rows : List SiteData}
open Refresh (Fate Prepared Working Processed Preserved Active)
open CutList (ClosedSite)
variable {a : Enclosed w t} {post pre prev next : List SiteData}
  {g g' : Heap} {n : ℕ} {y : SiteData} {v : State}
variable {v₀ : Register}

def baseHeap (w : Work root I J K G u b flip p xs h f src out) := w.o ∪ (w.ext ∪ f)

theorem initial_region (a : Enclosed w t) :
    Region t.heap (baseHeap w) (w.sites.flatMap SiteData.ids) ∧
      Split (baseHeap w) w.o (w.ext ∪ f) := by
  obtain ⟨_,core,patch,part,keys,_⟩ := a.frame
  rw [part.eq] at patch
  obtain ⟨sp,sep⟩ := patch.swap part.sep
  exact ⟨Region.of_split sp keys w.unique,rfl,sep⟩

theorem Frame.region (a : Enclosed w t) (frame : Frame w t g rows)
    (work : Working w g rows) : Region g (baseHeap w) (rows.flatMap SiteData.ids) := by
  have old := (initial_region a).1
  have iff_ (i) : i ∈ g ∧ i ∉ rows.flatMap SiteData.ids ↔ i ∈ baseHeap w := by
    rw [show i ∈ g ∧ i ∉ rows.flatMap SiteData.ids ↔ i ∈ domain g rows by
      simp only [domain,Finset.mem_sdiff,Finmap.mem_keys,List.mem_toFinset],frame.1,domain,Finset.mem_sdiff,Finmap.mem_keys,List.mem_toFinset,old.domain]
    exact ⟨fun h => h.1.resolve_left h.2,fun m => ⟨.inr m,fun y => old.free i y m⟩⟩
  refine ⟨work.nd,fun i m bad => ((iff_ _).mpr bad).2 m,?_,?_⟩
  · intro i
    rw [←iff_]
    exact ⟨fun mem => or_iff_not_imp_left.mpr fun ne => ⟨mem,ne⟩,fun e =>
      e.elim (work.live _) And.left⟩
  intro i row rd
  exact frame.2 i (fun m => old.free i m (Finmap.mem_of_lookup_eq_some rd)) row (old.keep _ _ rd)

theorem Refreshed.region (ok : Refreshed a r v₀ rows n) :
    Region r.heap (baseHeap w) (rows.flatMap SiteData.ids) ∧ Contains w.ext (baseHeap w) ∧
      Split (baseHeap w) w.o (w.ext ∪ f) := by
  have sp := (initial_region a).2
  refine ⟨ok.frame.region a ok.work,?_,sp⟩
  exact fun i row read => (swapSplit sp).read ((Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some read)).trans read)

theorem Refreshed.patch (ok : Refreshed a r v₀ rows n) :
    ∃ rest core, Split r.heap w.o rest ∧ Split rest core (w.ext ∪ f) ∧
      core.keys = (rows.flatMap SiteData.ids).toFinset ∧
      Padded {w.z with heap := r.heap} (frontSource w.post).patch.rows w.q w.o := by
  obtain ⟨reg,_,sep⟩ := ok.region
  obtain ⟨core,sp,keys⟩ := reg.split
  rw [sep.eq] at sp
  obtain ⟨first,last⟩ := sp.swap sep.sep
  exact ⟨_,core,first,⟨rfl,last⟩,keys,w.tree⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Launch
