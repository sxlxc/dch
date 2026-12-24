module
public import DCH.Unified.Merger.DisjointCoreCreate.Payload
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

open Overlay Seeding
namespace Archive

variable {S T : Finset Point} {G : Finset Shortcut} {tab : CandidateTable S}
  {t : Params} {cs : List (PointCertificate S T G)} {parts : List (HeldSegment T G tab)}
  {arr last : ColumnArray (UpperChain S)} {n k : ℕ} {ss : List SiteData}

theorem groups (load : Load tab cs arr parts last n k)
    (tile : ∀ z ∈ parts, SiteBand.Tiling (discretize T G) z.a.point.1 z.b.point.1 (cellBands z.cells))
    (rows : List.Forall₂ (Matches t S T G)
      ((parts.map Seeding.columns).flatMap (spans (cs.map fun c => c.origin.1))) ss) :
    ∃ gs : List (List SiteData), gs.flatten = ss ∧
      parts.Forall₂ (fun z block => aligned t z.cells block ∧
        SiteBand.Tiling (discretize T G) z.a.point.1 z.b.point.1 (cellBands z.cells)) gs := by
  induction load generalizing ss with
  | done =>
    cases rows
    exact ⟨[],rfl,.nil⟩
  | step keys _ _ keep _ ih =>
    rw [List.map_cons,List.flatMap_cons,selected] at rows
    obtain ⟨head,tail,rfl,l,r⟩ := partition rows
    obtain ⟨gs,eq,aligned_⟩ := ih (fun z m => tile z (.tail _ m)) r
    refine ⟨head::gs,by rw [List.flatten_cons,eq],.cons ⟨align keep ?_,
      tile _ List.mem_cons_self⟩ aligned_⟩
    rw [keys]
    exact l

def originColumns (xs : List Selected) := xs.map fun x => x.origin.1

theorem certified {A B : List Point} {ha : A = UpperChain A.toFinset}
    (d : Directional A B ha) (run : d.Runs) (ok : d.Correct) (tiled : Tiled d)
    (rows : List.Forall₂ (Matches t A.toFinset B.toFinset d.out.cuts.toFinset)
      ((realBands A B).flatMap (spans (originColumns d.out.selections))) ss) :
    Certified t A B d.out.cuts.toFinset ss := by
  have eq := run.columns.trans ok.actual
  rw [← eq,← run.labels,originColumns,List.map_map] at rows
  obtain ⟨gs,h,groups_⟩ := groups run.traces tiled rows
  exact ⟨ha,d.pieces,gs,eq,h,groups_⟩

end Archive
end DCH.Unified.Merger.DisjointCoreCreate
