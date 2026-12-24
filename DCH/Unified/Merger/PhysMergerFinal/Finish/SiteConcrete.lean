module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SiteClear
import Mathlib.Tactic

/-! The concrete site invariant records the full physical payload independent of logical ordering. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate SpineCore DisjointCoreWindow ArchivePath
open TieBookWrapper (Heap Row Split)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 300000

namespace GraphRows
variable {x : Data} {root : ℕ} {h g k : Heap} {i : ℕ} {b d : Bool}
  {z y : SiteData} {s : List SiteData} {r : Row} {ns : List ℕ}
  {tab : IncidentTable} {j : Fin 10} {o : OwnerRec}

open TwoPhaseEngine Indexing

structure Concrete (h : Heap) (z : SiteData) : Prop where
  linked : LinkedSite h z
  clear : Clear h z
  own : Own h z
  vacant : ∀ i r, z.storage.lookup i = some r → r 9 = .scalar 0 → z.handle = .ptr i → r 8 = .nil

theorem Concrete.replace (a : Concrete h z)
    (hdr : Indexing.Reads g z)
    (keep : Retiring.Fields h g z.addr (fun j => j = 7 ∨ j = 8))
    (body : ∀ i ∈ z.ids.tail, g.lookup i = h.lookup i) :
    Concrete g z := by
  refine ⟨linked_body a.linked hdr body,?_,?_,a.vacant⟩
  · intro own row lk
    obtain ⟨_,_,_,_,src⟩ := a.linked.header
    obtain ⟨_,rd,eq⟩ := keep _ src
    cases Option.some.inj (lk.symm.trans rd)
    obtain ⟨l,r⟩ := a.clear own _ src
    exact ⟨(eq 7 (.inl rfl)).trans l,(eq 8 (.inr rfl)).trans r⟩
  intro o mo
  obtain ⟨_,rd,cols⟩ := a.own _ mo
  have m : o.addr ∈ z.ids.tail := by simp [SiteData.ids,show z.owner = some o from mo]
  exact ⟨_,(body _ m).trans rd,cols⟩

theorem Concrete.move (a : Concrete h z)
    (keep : ∀ i ∈ z.ids, g.lookup i = h.lookup i) : Concrete g z := by
  have same := keep z.addr List.mem_cons_self
  apply a.replace (by rw [Reads,same];exact a.linked.header) (Retiring.Fields.of_eq same)
  exact fun _ m => keep _ (List.mem_of_mem_tail m)

theorem Concrete.refresh (a : Concrete h z) (tags : Relabel.Links) :
    Concrete h (Incident.site tags z) := by
  have h := a.linked
  refine ⟨⟨?_,?_,?_,?_,h.tree,h.closed,?_⟩,?_,?_,a.vacant⟩
  · obtain ⟨p,q,l,r,rd⟩ := h.header
    refine ⟨p,q,l,r,?_⟩
    simpa [Incident.site,Incident.bound,SiteData.flags,siteRow,Option.map_map,Function.comp_def,
      Incident.owner] using rd
  · rw [Incident.site,Incident.boundRow_eq];exact h.low
  · rw [Incident.site,Incident.boundRow_eq];exact h.high
  · intro u m
    have src : ∃ l, (l ∈ z.lo.line ∨ l ∈ z.hi.line) ∧ Incident.line tags l = u := by
      rcases m with m|m
      · obtain ⟨l,mem,eq⟩ := Option.map_eq_some_iff.mp m
        exact ⟨_,.inl mem,eq⟩
      obtain ⟨l,mem,eq⟩ := Option.map_eq_some_iff.mp m
      exact ⟨_,.inr mem,eq⟩
    obtain ⟨l,mem,rfl⟩ := src
    simpa [Incident.line,lineRow,Option.map_map,Function.comp_def,Relabel.loc] using h.lines l mem
  · rw [Incident.entries]
    exact h.splitter
  · intro own
    apply a.clear
    intro none_
    exact own (by simp [Incident.site,none_])
  intro o m
  obtain ⟨o',mem,rfl⟩ := Option.map_eq_some_iff.mp m
  exact a.own o' mem

end GraphRows
end DCH.Unified.Merger.PhysMergerFinal.Finish
