module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FourArchive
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
namespace Indexing
open HitBalance (Slot)
variable {M : Layout} {x : Data} {d b : Bool} {s t : HitBalance.Slot}
  {v w : Loc} {l : Line} {c k : Cut} {ss : List SiteData}


structure UniqueAddress (M : Layout) (x : Data) : Prop where
  body : x.bodyIds.Nodup
  inject : ∀ v ∈ x.all, ∀ w ∈ x.all, M.index v = M.index w → v = w
  off : ∀ i ∈ x.all.map M.index, i ∉ (x.cuts false ++ x.cuts true).map Cut.addr

theorem in_all (m : v ∈ x.lane d) : v ∈ x.all := by
  cases d
  · exact List.mem_append_left _ m
  exact List.mem_append_right _ m

namespace UniqueAddress
variable (ok : UniqueAddress M x)
include ok

theorem locators : (x.all.map Loc.cache).Nodup := by
  have h := ok.body
  simp only [Data.bodyIds,Data.ids,List.tail_cons,List.nodup_append] at h
  exact h.1.1.1.2.1

theorem heads : ((x.cuts false ++ x.cuts true).map Cut.addr).Nodup := by
  have h := ok.body
  simp only [Data.bodyIds,Data.ids,List.tail_cons,List.nodup_append] at h
  exact (Cut.addr_sub _).nodup h.1.2.1

theorem copies (m : v ∈ x.all) (n : c ∈ x.cuts false ++ x.cuts true) : v.cache ∉ c.ids := by
  intro hit
  have h := ok.body
  simp only [Data.bodyIds,Data.ids,List.tail_cons,List.nodup_append] at h
  apply h.1.2.2 _ _ _ (List.mem_flatMap.mpr ⟨_,n,hit⟩) rfl
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem m))

theorem identify (m : c ∈ x.cuts false ++ x.cuts true)
    (n : k ∈ x.cuts false ++ x.cuts true) {i : ℕ} (left : i ∈ c.ids) (right : i ∈ k.ids) :
    c = k := by
  have h := ok.body
  simp only [Data.bodyIds,Data.ids,List.tail_cons,List.nodup_append] at h
  obtain ⟨j,lj,ej⟩ := List.mem_iff_getElem.mp m
  obtain ⟨l,ll,el⟩ := List.mem_iff_getElem.mp n
  have pw := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp h.1.2.1).2
  rcases lt_trichotomy j l with lt|eq|lt
  · have dis := pw j l lj ll lt
    rw [ej,el] at dis
    exact (dis left right).elim
  · subst l;exact ej.symm.trans el
  have dis := pw l j ll lj lt
  rw [ej,el] at dis
  exact (dis right left).elim

theorem distinct (m : s ∈ HitBalance.slots x d) (n : t ∈ HitBalance.slots x b)
    (eq : address M s = address M t) : d = b ∧ s = t := by
  rcases s with v|c <;> rcases t with w|k <;> simp only [address] at eq
  · have mv : v ∈ x.lane d := by simpa [HitBalance.slots] using m
    have mw : w ∈ x.lane b := by simpa [HitBalance.slots] using n
    obtain rfl := ok.inject v (in_all mv) w (in_all mw) eq
    refine ⟨?_,rfl⟩
    have a := ok.locators
    rw [Data.all,List.map_append] at a
    have no := (List.nodup_append.mp a).2.2
    cases d <;> cases b <;> try rfl
    · exact (no _ (List.mem_map_of_mem mv) _ (List.mem_map_of_mem mw) rfl).elim
    exact (no _ (List.mem_map_of_mem mw) _ (List.mem_map_of_mem mv) rfl).elim
  · have mv : v ∈ x.lane d := by simpa [HitBalance.slots] using m
    have mk : k ∈ x.cuts b := by simpa [HitBalance.slots] using n
    exact (ok.off _ (List.mem_map_of_mem (in_all mv))
      (List.mem_map.mpr ⟨_,Cut.both mk,eq.symm⟩)).elim
  · have mc : c ∈ x.cuts d := by simpa [HitBalance.slots] using m
    have mw : w ∈ x.lane b := by simpa [HitBalance.slots] using n
    exact (ok.off _ (List.mem_map_of_mem (in_all mw))
      (List.mem_map.mpr ⟨_,Cut.both mc,eq⟩)).elim
  have mc : c ∈ x.cuts d := by simpa [HitBalance.slots] using m
  have mk : k ∈ x.cuts b := by simpa [HitBalance.slots] using n
  obtain rfl := List.inj_on_of_nodup_map ok.heads (Cut.both mc) (Cut.both mk) eq
  refine ⟨?_,rfl⟩
  have a := ok.heads
  rw [List.map_append] at a
  have no := (List.nodup_append.mp a).2.2
  cases d <;> cases b <;> try rfl
  · exact (no _ (List.mem_map_of_mem mc) _ (List.mem_map_of_mem mk) rfl).elim
  exact (no _ (List.mem_map_of_mem mk) _ (List.mem_map_of_mem mc) rfl).elim

end UniqueAddress
end Indexing

end DCH.Unified.Merger.PhysMergerFinal.Finish
