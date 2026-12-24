module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecBodyLane
public import DCH.Unified.Merger.PhysMergerFinal.Finish.GraphAssembly
import Mathlib.Tactic

/-! Both lane indices and both archives in the reconstructed base heap. -/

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

theorem node_fresh (nd : x.bodyIds.Nodup) (m : v ∈ x.all) :
    v.node ∉ x.all.map Loc.addr ∧ v.node ∉ Extract.area x := by
  simp only [Data.bodyIds,Data.ids,List.tail_cons,List.nodup_append] at nd
  have hit := List.mem_map_of_mem (f:=Loc.node) m
  refine ⟨fun n => nd.1.1.2.2 _ (List.mem_append_left _ n) _ hit rfl,?_⟩
  have lane := List.mem_append_right (x.all.map Loc.addr ++ x.all.map Loc.cache) hit
  intro a
  rcases List.mem_append.mp a with a|a
  · rcases List.mem_append.mp a with a|a
    · exact nd.1.1.2.2 _ (List.mem_append_right _ a) _ hit rfl
    exact nd.1.2.2 _ lane _ a rfl
  exact nd.2.2 _ (List.mem_append_left _ lane) _ a rfl

theorem side_of_row (rows : FullLanes h d vs) (m : v ∈ vs) : v.side = d := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  exact (rows.cells i hi).1

include w
theorem Repaired.shortcut (rows : Canonical y q) (m : v ∈ y.all) (mark : i ∈ v.shortcut) :
    i ∈ (y.cuts v.side).map Cut.addr := by
  rw [w.cuts]
  have inside := w.prepared.inside
  obtain ⟨_,_,_,live,_⟩ := inside.layout.physical
  obtain ⟨d,m⟩ : ∃ d, v ∈ y.lane d :=
    (List.mem_append.mp m).elim (fun k => ⟨false,k⟩) (fun k => ⟨true,k⟩)
  rcases w.parts m with ⟨old,_⟩|⟨rfl,fresh⟩
  · exact live.graph.shortcut _ (inAll old) _ mark
  obtain ⟨_,_,prior,_⟩ := w.prepared.model.span
  have pivot : a.pivot ∈ x.lane d := by simp [prior]
  have hit := inside.buried.fresh inside.layout w.prepared.model inside.call.pivot.2.2.2 v fresh
  rw [side_of_row (rows d) m,←lane_side live.graph pivot]
  exact live.graph.shortcut _ (inAll pivot) _ (hit ▸ mark)

include pro stk
theorem Repaired.body_tracks :
    DisjointCoreBack.Tracks y y.jump (GraphRows.body (Codec.candidate x y ll rr stream)
      (finalHeap win D I J G u' p q)) := by
  apply (w.tracks pro.mask).move
  intro d i mi
  obtain ⟨v,m,rfl⟩ := List.mem_map.mp mi
  have mv : v ∈ y.all := inAll (x:=y) (b:=d) m
  have nd : (Codec.candidate x y ll rr stream).bodyIds.Nodup := (List.nodup_cons.mp stk.unique).2
  have n : v ∈ (Codec.candidate x y ll rr stream).all := mv
  obtain ⟨off,away⟩ := node_fresh nd n
  have ne : v.node ≠ root :=
    fun e => (List.nodup_cons.mp (stk.unique (stream:=stream) (ll:=ll) (rr:=rr))).1
      (e ▸ body_in (node_key n))
  have known := body_in (node_key n)
  have mem : v.node ∈ (finalHeap win D I J G u' p q) := by
    rw [←Finmap.mem_keys,stk.final (stream:=stream) pro.mask,List.mem_toFinset]
    exact List.mem_append_left _ (List.mem_cons_of_mem _ known)
  obtain ⟨_,rd⟩ := Finmap.mem_iff.mp mem
  rw [GraphRows.body,GraphRows.mapped_read _ known rd,GraphRows.stripped,ite_eq_right off,
    GraphRows.rewind_off away,←rd,pro.outside off ne,pro.mask.outside off]

theorem Repaired.pieces (logic : Logical (Codec.candidate x y ll rr stream) J G u')
    (clean : Boundaries (Codec.candidate x y ll rr stream)) (free : y.Unanchored)
    (rows : Canonical y q) :
    GraphRows.Pieces (Codec.candidate x y ll rr stream)
      (GraphRows.body (Codec.candidate x y ll rr stream) (finalHeap win D I J G u' p q)) := by
  obtain ⟨_,_,live,ov⟩ := stk.valid
  refine ⟨?_,w.resident pro stk live ov logic clean,(List.nodup_cons.mp stk.unique).2,
    GraphRows.mapped_keys ..,pro.rim.1,hull_simple logic stk.unique pro.rim.1,free,
    fun _ m _ hit => w.shortcut rows m hit⟩
  intro d
  have cuts := w.cut_layers pro stk live ov d
  exact ⟨w.body_cells pro stk logic free rows d,(w.body_tracks pro stk (stream:=stream)).lane d,
    cuts,cut_chain cuts⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
