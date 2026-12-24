module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecHits
public import DCH.Unified.Merger.PhysMergerFinal.Finish.GraphPlacement
import Mathlib.Tactic

/-! Recover the origin and owner slot indices of the new physical graph. -/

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

theorem origins_current :
    (∃ z ∈ (candidate x y ll rr stream).both, OriginAt z d v ∧ i = z.addr) ↔
      ∃ z ∈ x.both, OriginAt z d v ∧ i = z.addr := by
  have same : (candidate x y ll rr stream).both = x.both.map (revise ll rr) := by
    rw [Data.both,Data.both,List.map_append];rfl
  rw [same]
  constructor
  · rintro ⟨_,mz,origin,e⟩
    obtain ⟨z,m,rfl⟩ := List.mem_map.mp mz
    exact ⟨_,m,origin,e⟩
  rintro ⟨z,m,origin,e⟩
  exact ⟨_,List.mem_map_of_mem m,origin,e⟩

theorem known_origin (graph : Graph x root base) (mz : z ∈ x.both)
    (origin : OriginAt z d v) : v ∈ x.all := by
  obtain ⟨b,m⟩ := Log.group mz
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  obtain ⟨_,left,right,_⟩ := (graph.resident b).rows i hi
  rw [←origin.2]
  cases d
  · exact left.1
  exact right.1

include w stk
theorem Repaired.origin_exact (tbl : Table y tab seat os current) :
    Origins.Exact (Codec.candidate x y ll rr stream) seat := by
  obtain ⟨_,_,live,_⟩ := stk.valid
  intro v mv d i
  rw [origins_current,Origins.get,tbl.left,tbl.right]
  obtain ⟨b,m⟩ : ∃ b, v ∈ y.lane b :=
    (List.mem_append.mp mv).elim (fun k => ⟨false,k⟩) (fun k => ⟨true,k⟩)
  rcases w.parts m with ⟨old,_⟩|⟨_,fresh⟩
  · rw [stk.old v (inAll old)]
    exact live.origins _ (inAll old) _ _
  rw [stk.new v fresh]
  constructor
  · cases d <;> intro h <;> contradiction
  rintro ⟨z,mz,origin,_⟩
  exact (w.new_off fresh (known_origin live.graph mz origin)).elim

include pro
theorem Repaired.live (logic : Logical (Codec.candidate x y ll rr stream) J G u')
    (clean : Boundaries (Codec.candidate x y ll rr stream)) (free : y.Unanchored)
    (rows : Canonical y q)
    (tbl : Table y tab seat (DisjointCoreFront.owners (Codec.candidate x y ll rr stream))
      (dressed ll rr done_)) :
    let z := Codec.candidate x y ll rr stream
    let h := finalHeap win D I J G u' p q
    LiveGraph z root (GraphRows.base z root h) (GraphRows.placed z root seat h) seat := by
  let z := Codec.candidate x y ll rr stream
  let h := finalHeap win D I J G u' p q
  have raw := w.raw pro stk tbl
  have hits := w.hit_index stk logic tbl
  have pieces := w.pieces pro stk logic clean free rows
  have fresh : root ∉ GraphRows.body z h := by
    rw [← Finmap.mem_keys,pieces.cover,List.mem_toFinset]
    exact raw.head_free
  exact ⟨(pieces.of_resident logic.index hits).mount fresh,raw.placement,
    fun _ m => occupied_iff.mp (tbl.exact_ _ m),w.origin_exact stk tbl,hits⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
