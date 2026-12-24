module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecHeader
public import DCH.Unified.Merger.PhysMergerFinal.Finish.GraphProjection
import Mathlib.Tactic

/-! The overlay can mask only field eight of a cache. Its other writable fields lie in the archive or in the cut list. -/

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

open GraphRows
variable {r : Row} {patch : SpineCore.Patch}

theorem vacancy {xs : List SpineCore.Entry} {d : SpineCore.Phase}
    (ok : SpineCore.Path g d xs) (m : patch ∈ xs.map d.patch) : patch.Vacant g := by
  induction xs with
  | nil => contradiction
  | cons z zs ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact ok.1.vacant
    exact ih ok.2 m

theorem prior_read (live : LiveGraph x root base outer tab) (ov : SpineOverlay x outer h)
    (read : outer.lookup i = some r) :
    ∃ row, h.lookup i = some row ∧ GraphRows.rewind x i row = r := by
  obtain ⟨row,rd,all⟩ := ov.rows _ _ read
  refine ⟨_,rd,?_⟩
  funext j
  unfold GraphRows.rewind
  split
  · rename_i p
    obtain ⟨z,n,rfl,eq⟩ := p
    have free : z.Vacant outer := by
      simp only [schedule,List.mem_append,List.not_mem_nil,or_false] at n
      rcases n with n|n|n|n|n|n <;> exact vacancy (paths live _ _) n
    obtain ⟨_,lk,one,two⟩ := free
    cases Option.some.inj (lk.symm.trans read)
    rcases eq with rfl|rfl
    · exact one.symm
    exact two.symm
  rename_i free
  exact (all j).resolve_right (fun a => free a.2.2.2)

theorem port_cache (nd : (x.ids root).Nodup) (mv : v ∈ x.all) :
    GraphRows.port x v.cache j ↔ j = 8 := by
  constructor
  · rintro ⟨p,mp,eq,hit⟩
    have cache := cache_key mv
    have live (d) (phase : SpineCore.Phase)
        (m : p ∈ (jobs x d phase).map phase.patch) : j = 8 := by
      obtain ⟨e,me,rfl⟩ := List.mem_map.mp m
      cases phase with
      | lane =>
        obtain ⟨z,_,rfl⟩ := List.mem_map.mp me
        exact hit.elim id id
      | site =>
        obtain ⟨z,mz,rfl⟩ := List.mem_map.mp me
        have mem : z ∈ x.both := by cases d <;> simp [Data.both,mz]
        have free : v.cache ∉ x.both.flatMap SiteData.ids :=
          fun k => (List.nodup_append.mp (List.nodup_cons.mp nd).2).2.2 _
            (List.mem_append_left _ cache) _ k rfl
        apply False.elim
        apply free
        rw [←eq]
        exact List.mem_flatMap.mpr ⟨z,mem,by cases e : z.owner <;>
          simp [SiteData.ids,siteEntry,Phase.patch,e]⟩
      | cut =>
        obtain ⟨z,mz,rfl⟩ := List.mem_map.mp me
        have mem : z ∈ x.cuts false ++ x.cuts true := by cases d <;> simp [mz]
        exact ((List.nodup_append.mp (List.nodup_append.mp (List.nodup_cons.mp nd).2).1).2.2 _
          cache _ (List.mem_flatMap.mpr ⟨z,mem,List.mem_cons_self⟩) eq.symm).elim
    simp only [schedule,List.mem_append,List.not_mem_nil,or_false] at mp
    rcases mp with m|m|m|m|m|m <;> exact live _ _ m
  rintro rfl
  refine ⟨Phase.lane.patch (laneEntry v),?_,rfl,.inl rfl⟩
  rcases List.mem_append.mp mv with m|m
  · exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_map_of_mem m))
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_map_of_mem m)))

theorem rewind_cache (nd : (x.ids root).Nodup) (mv : v ∈ x.all) (r : Row) :
    GraphRows.rewind x v.cache r = Function.update r 8 .nil := by
  funext j
  simp [GraphRows.rewind,port_cache nd mv,Function.update_apply]

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
