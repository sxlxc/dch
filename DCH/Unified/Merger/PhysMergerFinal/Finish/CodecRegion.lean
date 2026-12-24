module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecMetadata
import Mathlib.Tactic

/-! Away from the edited lanes, the old and new certificates have the same overlay fields. Cut and archived site rows outside bridge contacts are physically unchanged. -/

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

def region (x : Data) := cutKeys x ++ x.both.flatMap SiteData.ids

theorem zone_id (m : i ∈ region x) (r : ℕ) : i ∈ x.ids r := by
  apply List.mem_cons.mpr
  right
  rcases List.mem_append.mp m with l|l
  · exact List.mem_append_left _ (List.mem_append_right _ l)
  exact List.mem_append_right _ l

theorem zone_off (nd : (x.ids root).Nodup) (m : i ∈ region x) : i ≠ root ∧ i ∉ laneIds x := by
  obtain ⟨head,tail⟩ := List.nodup_cons.mp nd
  obtain ⟨cut,_,site⟩ := List.nodup_append.mp tail
  obtain ⟨_,_,off⟩ := List.nodup_append.mp cut
  rcases List.mem_append.mp m with hit|hit
  · have pos := List.mem_append_left (x.both.flatMap SiteData.ids) (List.mem_append_right (laneIds x) hit)
    exact ⟨fun e => head (e ▸ pos),fun n => off _ n _ hit rfl⟩
  exact ⟨fun e => head (List.mem_append_right _ (e ▸ hit)),
    fun n => site _ (List.mem_append_left _ n) _ hit rfl⟩

def permanent (x : Data) :=
  (jobs x false .site).map Phase.site.patch ++
  ((jobs x true .site).map Phase.site.patch ++
  ((jobs x false .cut).map Phase.cut.patch ++
  ((jobs x true .cut).map Phase.cut.patch ++ [])))

theorem beyond {p : SpineCore.Patch} (off : i ∉ laneIds x) (eq : p.addr = i) :
    p ∈ schedule x ↔ p ∈ permanent x := by
  have free (d) : p ∉ (jobs x d .lane).map Phase.lane.patch := by
    intro m
    obtain ⟨e,n,rfl⟩ := List.mem_map.mp m
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp n
    exact off (eq ▸ cache_key (inAll mv))
  simp only [schedule,List.mem_append,free,false_or,permanent]

include w
theorem Repaired.region : Codec.region (Codec.candidate x y ll rr stream) = Codec.region x := by
  have cuts : (Codec.candidate x y ll rr stream).cuts = x.cuts := w.cuts
  rw [Codec.region,Codec.region,both_ids,cutKeys,cutKeys,cuts]

theorem Repaired.permanent :
    Codec.permanent (Codec.candidate x y ll rr stream) = Codec.permanent x := by
  have cuts : (Codec.candidate x y ll rr stream).cuts = x.cuts := w.cuts
  have sites (d) :
      jobs (Codec.candidate x y ll rr stream) d .site = jobs x d .site := by
    change ((x.archive d).map (revise ll rr)).map siteEntry = _
    simp [List.map_map,siteEntry,revise,Function.comp_def,reowner_addr,SpineCore.jobs]
  rw [Codec.permanent,Codec.permanent,sites,sites]
  simp only [SpineCore.jobs,cuts]

variable (stk : Stock x y root h done_ a lo hi vs tab tab₀)
include stk

theorem Repaired.same_port {j : Fin 10} (m : i ∈ Codec.region x) :
    GraphRows.port (Codec.candidate x y ll rr stream) i j ↔ GraphRows.port x i j := by
  obtain ⟨_,_,live,_⟩ := stk.valid
  have before := (zone_off live.graph.unique m).2
  have after := (zone_off (stk.unique (ll:=ll) (rr:=rr) (stream:=stream))
    ((w.region).symm ▸ m)).2
  constructor
  · rintro ⟨p,n,eq,hit⟩
    rw [beyond after eq,w.permanent,←beyond before eq] at n
    exact ⟨_,n,eq,hit⟩
  rintro ⟨p,n,eq,hit⟩
  exact ⟨_,(beyond after eq).mpr (by rw [w.permanent];exact (beyond before eq).mp n),eq,hit⟩

include pro
theorem Repaired.region_off (m : i ∈ Codec.region x)
    (free : ∀ o ∈ DisjointCoreFront.owners x, i ≠ o.addr) :
    (finalHeap win D I J G u' p q).lookup i = h.lookup i := by
  obtain ⟨_,_,live,_⟩ := stk.valid
  have prior := zone_id m root
  have old := (zone_off live.graph.unique m).2
  have post : i ∈ Codec.region (Codec.candidate x y ll rr stream) := by rw [w.region];exact m
  obtain ⟨top,out⟩ := zone_off stk.unique post
  have off : i ∉ y.all.map Loc.addr := fun n =>
    out (List.mem_append_left _ (List.mem_append_left _ n))
  rw [pro.outside off top,w.stable stk (zone_id post root) free,(w.intact prior old).1]

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
