module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecStoredBound
import Mathlib.Tactic

/-! Both archives, their separating trees, and all line and owner pointers in the reconstructed body. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList
open Start.Bridge
open DCH.Merger.Physical
open DisjointCoreBack LocalSearch GuardWindowBridge Schedule
open DCH.JoinDelete.Physical (Directory)
open DisjointCoreCreate.Bridge (Consecutive from_adjacent)
open Set Overlay
variable {b : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params} {p : Point} {k : ℕ}
  {A B : Inputs} {S T : Finset Point} {o : OwnerRec} {z : SiteData}
  {src dst : Loc} {item : Event} {done_ q : Heap} {D : Directory} {u' : Name}
  {k₁ k₂ : ℕ} {s t : Whole} {win : Hull.Window} {ll rr : Option Refit}
  {stream : List Loc} {α β : ℕ} {idx : IncidentRec} {tab : IncidentTable}
  (w : Repaired root I J K G u b p pkt h g f s t x y a lo hi vs done_ k₁ k₂ ll rr win)


open ArchivePath TaggedLane Crossing
variable {tab₀ : IncidentTable} {base outer : Heap} {col : Fin 4} {j : Fin 10}
  {os : List OwnerRec} {ws : Port → Word}

variable {reg : Fin WSlate → Word} {z₀ : Refit} {opt : Option Refit} {current : Heap}
  {seat : IncidentTable} {new_ : OwnerRec}
open TieBookWrapper (values delivered)
variable (pro : Candidate D root I J K G u u' p x y done_ q ll rr win stream)
variable (stk : Stock x y root h done_ a lo hi vs tab tab₀)

theorem site_sub (logic : Logical x I K u) (m : z ∈ x.archive d) :
    z.inner.Sublist (x.lane d) := by
  cases own : z.owner with
  | some o =>
    obtain ⟨_,cert⟩ := logic.cert.exists
    rw [((cert.directions d).crossings _ m o own).1]
    exact List.nil_sublist ..
  | none =>
    obtain ⟨xs,ys,span,_⟩ := logic.index.span d z m own
    rw [span]
    exact (List.sublist_append_right ..).trans (List.sublist_append_left ..)

theorem site_row (z : SiteData) (l r : Word) :
    siteRow (revise ll rr z) l r = siteRow z l r := by
  simp only [siteRow,SiteData.flags,revise,Option.map_map,Function.comp_def,reowner_addr]


include w pro stk
theorem Repaired.resident (live : LiveGraph x root base outer tab₀)
    (ov : SpineOverlay x outer h)
    (logic : Logical (Codec.candidate x y ll rr stream) J G u')
    (clean : Boundaries (Codec.candidate x y ll rr stream)) (d : Bool) :
    Resident (Codec.candidate x y ll rr stream) (GraphRows.body (Codec.candidate x y ll rr stream)
      (finalHeap win D I J G u' p q)) d := by
  have old := live.graph.resident d
  have sites : (Codec.candidate x y ll rr stream).archive d = (x.archive d).map (revise ll rr) := rfl

  have keys : ((Codec.candidate x y ll rr stream).archive d).map SiteData.addr =
      (x.archive d).map SiteData.addr := by rw [sites,List.map_map];rfl
  constructor
  · intro i hi
    have prior : i < (x.archive d).length := by simpa only [sites,List.length_map] using hi
    obtain ⟨rd,l,r,closed,owners⟩ := old.rows i prior
    have mz := List.getElem_mem prior
    have at_ : ((Codec.candidate x y ll rr stream).archive d)[i] =
        revise ll rr (x.archive d)[i] := by simp only [sites,List.getElem_map]
    dsimp only
    rw [keys,at_,site_row]
    refine ⟨w.site_read pro stk live ov mz List.mem_cons_self rd,
      w.bound_read pro stk live ov logic clean mz List.mem_cons_self l,
      w.bound_read pro stk live ov logic clean mz (by simp [revise]) r,closed,?_⟩
    intro o mo
    obtain ⟨o,own,rfl⟩ := Option.map_eq_some_iff.mp mo
    have pos : o ∈ DisjointCoreFront.owners x := List.mem_filterMap.mpr ⟨_,joined_site mz,own⟩
    rw [reowner_addr]
    have all := w.members pos
    simp only [List.cons_subset,List.nil_subset,and_true] at all
    have src : (reowner ll rr o).leftSrc = o.leftSrc := reowner_sources _ _ _ false
    have dst : (reowner ll rr o).rightSrc = o.rightSrc := reowner_sources _ _ _ true
    rw [src,dst]
    exact ⟨w.owner_body pro stk live ov pos (owners o own).1,all⟩
  · intro z mz
    obtain ⟨z,m,rfl⟩ := List.mem_map.mp mz
    exact old.keyOrder z m
  intro z mz
  have sub := site_sub logic mz
  obtain ⟨z,m,rfl⟩ := List.mem_map.mp mz
  obtain ⟨_,size,data,held,pin⟩ := old.trees z m
  refine ⟨sub,size,data,?_,pin⟩
  intro i row lk
  have mem := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some (show z.storage.lookup i = some row from lk))
  exact w.site_read pro stk live ov m (by simp [SiteData.ids,unowned,mem]) (held _ _ lk)

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
