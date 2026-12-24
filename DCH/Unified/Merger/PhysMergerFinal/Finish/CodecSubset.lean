module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecRegion
import Mathlib.Tactic

/-! Unchanged subregions, including archived splitter storage, in the reconstructed body. -/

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

private theorem divide (zs : List SiteData) :
    (zs.flatMap SiteData.ids).Perm
      (zs.flatMap (fun z => (unowned z).ids) ++ (zs.filterMap SiteData.owner).map OwnerRec.addr) := by
  induction zs with
  | nil => exact .nil
  | cons z zs ih =>
    have split : z.ids.Perm ((unowned z).ids ++ (z.owner.map OwnerRec.addr).toList) := by
      simp only [SiteData.ids,unowned,Option.map_none,Option.toList_none,List.append_nil]
      have swap (l u v : List ℕ) : (l ++ u ++ v).Perm (l ++ v ++ u) := by
        rw [List.append_assoc,List.append_assoc l v]
        exact List.perm_append_comm.append_left _
      exact swap _ _ _
    rw [List.flatMap_cons,List.flatMap_cons]
    refine (split.append ih).trans ?_
    cases e : z.owner with
    | none => simp [e]
    | some o =>
      simp only [List.filterMap_cons,e,Option.map_some,Option.toList_some,List.map_cons,
        List.append_assoc,List.cons_append,List.nil_append]
      exact List.Perm.append_left _ List.perm_middle.symm

theorem site_not_owner (nd : (x.ids root).Nodup)
    (m : i ∈ siteRows x) : ∀ o ∈ DisjointCoreFront.owners x, i ≠ o.addr := by
  have n := (List.nodup_append.mp (List.nodup_cons.mp nd).2).2.1
  have off := (List.nodup_append.mp ((divide _).nodup_iff.mp n)).2.2
  exact fun _ mo => off _ m _ (List.mem_map_of_mem mo)

theorem cut_not_owner (nd : (x.ids root).Nodup)
    (m : i ∈ cutKeys x) : ∀ o ∈ DisjointCoreFront.owners x, i ≠ o.addr := by
  have off := (List.nodup_append.mp (List.nodup_cons.mp nd).2).2.2
  exact fun _ mo => off _ (List.mem_append_right _ m) _ (owner_in mo)

theorem kept_region (live : LiveGraph x root base outer tab₀) (ov : SpineOverlay x outer h)
    (m : i ∈ region x) (rd : base.lookup i = some row) :
    ∃ row', h.lookup i = some row' ∧ GraphRows.rewind x i row' = row := by
  have off := (zone_off live.graph.unique m).2
  refine prior_read live ov ((live.placed.keep _ (Finmap.mem_of_lookup_eq_some rd) ?_).trans rd)
  intro v mv
  have n := List.mem_toFinset.mp mv
  exact ⟨fun e => off (e.symm ▸ loc_key n),fun e => off (e.symm ▸ cache_key n)⟩

include w stk
theorem Repaired.read_region (m : i ∈ Codec.region x)
    (rd : current.lookup i = some row) :
    (GraphRows.body (Codec.candidate x y ll rr stream) current).lookup i =
      some (GraphRows.rewind x i row) := by
  have after : i ∈ Codec.region (Codec.candidate x y ll rr stream) := by rw [w.region]; exact m
  obtain ⟨off,n⟩ := zone_off stk.unique after
  have hit : i ∈ (Codec.candidate x y ll rr stream).bodyIds :=
    (List.mem_cons.mp (zone_id after root)).resolve_left off
  have out : i ∉ (Codec.candidate x y ll rr stream).all.map Loc.addr := fun a =>
    n (List.mem_append_left _ (List.mem_append_left _ a))
  rw [GraphRows.body,GraphRows.mapped_read _ hit rd,GraphRows.stripped,ite_eq_right out]
  congr 1
  funext j
  simp only [GraphRows.rewind,w.same_port stk m]

include pro
theorem Repaired.old_region (live : LiveGraph x root base outer tab₀)
    (ov : SpineOverlay x outer h) (m : i ∈ Codec.region x)
    (free : ∀ o ∈ DisjointCoreFront.owners x, i ≠ o.addr) (rd : base.lookup i = some row) :
    (GraphRows.body (Codec.candidate x y ll rr stream)
      (finalHeap win D I J G u' p q)).lookup i = some row := by
  obtain ⟨r,lk,eq⟩ := kept_region live ov m rd
  rw [w.read_region stk m ((w.region_off pro stk m free).trans lk),eq]

theorem Repaired.sites (ov : SpineOverlay x outer h) :
    SitesLinked (Codec.candidate x y ll rr stream) (finalHeap win D I J G u' p q) := by
  intro pre z post e
  rw [candidate_spine] at e
  obtain ⟨_,_,live,_⟩ := stk.valid
  have mz : z ∈ spine x := by rw [e];simp
  have pos : z.addr ∈ siteRows x :=
    List.mem_flatMap.mpr ⟨z,(SpineCore.Init.spine_scan x).sub mz,List.mem_cons_self⟩
  rw [w.region_off pro stk (List.mem_append_right _ (in_sites pos))
    (site_not_owner live.graph.unique pos)]
  exact ov.links pre z post e

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
