module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseCutBank
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Fuse
open DisjointCoreCreate Chord
variable {x dst : Data} {root : ℕ} {h g base k : Heap}
  {u c : Cut} {d b : Bool} {l r : Loc} {pre vs tail us : List Loc}
  {cs gone : List Cut} {t : TieBookWrapper.Mem}


open TieBookWrapper (Row)
open AdjacentRun
variable {i : ℕ} {v : Loc} {extra : List ℕ} {row : Row}

open GraphRows
variable {tab : IncidentTable} {placedHeap : Heap} {job : Job} {j : Fin 10}

theorem cut_not_addr (nd : (x.ids root).Nodup) (mc : c ∈ x.cuts b) (mi : i ∈ c.ids) :
    i ∉ x.all.map Loc.addr := fun m =>
  cut_not_loc nd mc mi (List.mem_append_left _ (List.mem_append_left _ m))

theorem cut_not_cache (nd : (x.ids root).Nodup) (mc : c ∈ x.cuts b) (mi : i ∈ c.ids) :
    i ∉ x.all.map Loc.cache := fun m =>
  cut_not_loc nd mc mi (List.mem_append_left _ (List.mem_append_right _ m))

theorem cut_port (nd : (x.ids root).Nodup) (mc : c ∈ x.cuts b) :
    GraphRows.port x c.addr j ↔ j = 8 ∨ j = 9 := by
  constructor
  · rintro ⟨p,mp,eq,hit⟩
    have go (d) (phase : SpineCore.Phase)
        (m : p ∈ (SpineCore.jobs x d phase).map phase.patch) : j = 8 ∨ j = 9 := by
      obtain ⟨e,me,rfl⟩ := List.mem_map.mp m
      cases phase with
      | lane =>
        obtain ⟨z,mz,rfl⟩ := List.mem_map.mp me
        exact (cut_not_cache nd mc List.mem_cons_self
          (List.mem_map.mpr ⟨z,mem_all mz,eq⟩)).elim
      | site =>
        obtain ⟨z,mz,rfl⟩ := List.mem_map.mp me
        have n : c.addr ∈ siteKeys x := by
          rw [←eq]
          exact List.mem_flatMap.mpr ⟨_,mem_both mz,by cases e : z.owner <;>
            simp [SiteData.ids,siteEntry,Phase.patch,e]⟩
        exact (siteCuts nd n (List.mem_flatMap.mpr ⟨_,mc,List.mem_cons_self⟩)).elim
      | cut =>
        obtain ⟨z,_,rfl⟩ := List.mem_map.mp me
        exact hit
    simp only [schedule,List.mem_append,List.not_mem_nil,or_false] at mp
    rcases mp with m|m|m|m|m|m <;> exact go _ _ m
  intro eq
  refine ⟨Phase.cut.patch (cutEntry c),?_,rfl,eq⟩
  have m : Phase.cut.patch (cutEntry c) ∈ (SpineCore.jobs x b .cut).map Phase.cut.patch :=
    List.mem_map_of_mem (List.mem_map_of_mem mc)
  cases b <;> simp only [schedule,List.mem_append] <;> tauto

theorem original_bank (live : LiveGraph x root base placedHeap tab) (ov : SpineOverlay x placedHeap h) :
    CutBank x h := by
  intro b c mc
  have eq (s t : Word) (j : Fin 10) (lo : 3 ≤ j.val) (hi : j.val ≤ 6) :
      cutRow c s t j = cutRow c .nil .nil j := by
    fin_cases j <;> simp [cutRow] <;> simp at lo hi
  have old : ∃ s t, base.lookup c.addr = some (cutRow c s t) := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mc
    exact ⟨_,_,((live.graph.lanes b).cut i hi).2.2⟩
  obtain ⟨s,t,rd⟩ := old
  have lk := live.placed.keep _ (Finmap.mem_of_lookup_eq_some rd) (by
    intro v mv
    have z := List.mem_toFinset.mp mv
    exact ⟨fun e => cut_not_addr live.graph.unique mc List.mem_cons_self
      (List.mem_map.mpr ⟨v,z,e.symm⟩),fun e => cut_not_cache live.graph.unique mc
        List.mem_cons_self (List.mem_map.mpr ⟨v,z,e.symm⟩)⟩)
  obtain ⟨q,read,same⟩ := Codec.prior_read live ov (lk.trans rd)
  refine ⟨_,read,?_⟩
  intro j lo hi
  apply Eq.trans _ (eq s t j lo hi)
  have off : ¬GraphRows.port x c.addr j := by rw [cut_port live.graph.unique mc];omega
  rw [←same,GraphRows.rewind,ite_eq_right off]

theorem rewind_point (pt : TaggedPoint) :
    GraphRows.rewind x i (cutPointRow pt) = cutPointRow pt := by
  funext j
  unfold GraphRows.rewind
  split
  · rename_i hit
    have hi := hit.high
    fin_cases j <;> simp [cutPointRow] <;> simp at hi
  rfl

end Fuse

end DCH.Unified.Merger.PhysMergerFinal.Finish
