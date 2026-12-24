module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.GraphOverlay
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ArchiveHalves
import Mathlib.Tactic

/-! The archive overlay uses a plain header or the corresponding crossing owner, never an unrelated record. -/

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

theorem site_key (m : z ∈ x.both) (mi : i ∈ z.ids) : i ∈ x.both.flatMap SiteData.ids :=
  List.mem_flatMap.mpr ⟨z,m,mi⟩

theorem site_eq (nd : x.bodyIds.Nodup) (m : z ∈ x.both) (mi : i ∈ z.ids)
    (n : y ∈ x.both) (ni : i ∈ y.ids) : z = y := by
  have distinct : (x.both.flatMap SiteData.ids).Nodup := (List.nodup_append.mp nd).2.1
  have pw : x.both.Pairwise (fun a b : SiteData => a ≠ b → List.Disjoint a.ids b.ids) :=
    (List.nodup_flatMap.mp distinct).2.imp (fun {a b} sep (_ : a ≠ b) => sep)
  let sym : Std.Symm (fun a b : SiteData => a ≠ b → List.Disjoint a.ids b.ids) :=
    ⟨fun _ _ sep ne => (sep ne.symm).symm⟩
  by_contra ne
  exact List.disjoint_left.mp (pw.forall_of_forall (fun _ _ bad => (bad rfl).elim) m n ne) mi ni

theorem owner_in (mo : o ∈ z.owner) : o.addr ∈ z.ids := by
  rw [SiteData.ids,show z.owner = some o from mo]
  simp

theorem from_site (m : z ∈ x.both) : Phase.site.patch (siteEntry z) ∈ schedule x := by
  obtain ⟨d,mz⟩ := Log.group m
  have hit : Phase.site.patch (siteEntry z) ∈ (jobs x d .site).map Phase.site.patch :=
    List.mem_map_of_mem (List.mem_map_of_mem mz)
  cases d <;> simp only [schedule,List.mem_append] <;> tauto

def siteField (z : SiteData) (i : ℕ) (j : Fin 10) : Prop :=
  (z.owner = none ∧ i = z.addr ∧ (j = 7 ∨ j = 8)) ∨
  ∃ o ∈ z.owner, i = o.addr ∧ (j = 6 ∨ j = 7)

theorem site_port (nd : x.bodyIds.Nodup) (m : z ∈ x.both) (mi : i ∈ z.ids) :
    port x i j ↔ siteField z i j := by
  constructor
  · rintro ⟨p,n,rfl,eq⟩
    have here := site_key m mi
    simp only [Data.bodyIds,Data.ids,List.tail_cons,List.nodup_append] at nd
    have away : p.addr ∉ x.all.map Loc.cache :=
      fun m => nd.2.2 _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ m)))
        _ here rfl
    have off : p.addr ∉ (x.cuts false ++ x.cuts true).flatMap Cut.ids :=
      fun m => nd.2.2 _ (List.mem_append_right _ m) _ here rfl
    have a : x.bodyIds.Nodup := by
      simpa only [Data.bodyIds,Data.ids,List.tail_cons,List.nodup_append] using nd
    suffices ∀ d phase, p ∈ (jobs x d phase).map phase.patch → siteField z p.addr j by
      simp only [schedule,List.mem_append,List.not_mem_nil,or_false] at n
      rcases n with n|n|n|n|n|n <;> exact this _ _ n
    intro d phase mem
    cases phase with
    | lane =>
      obtain ⟨_,hit,rfl⟩ := List.mem_map.mp mem
      obtain ⟨v,mv,rfl⟩ := List.mem_map.mp hit
      exact (away (List.mem_map_of_mem (show v ∈ x.all from by
        cases d
        · exact List.mem_append_left _ mv
        exact List.mem_append_right _ mv))).elim
    | cut =>
      obtain ⟨_,hit,rfl⟩ := List.mem_map.mp mem
      obtain ⟨c,mc,rfl⟩ := List.mem_map.mp hit
      exact (off ((Cut.addr_sub _).subset (List.mem_map_of_mem (show c ∈ x.cuts false ++ x.cuts true from by
        cases d
        · exact List.mem_append_left _ mc
        exact List.mem_append_right _ mc)))).elim
    | site =>
      obtain ⟨_,hit,rfl⟩ := List.mem_map.mp mem
      obtain ⟨v,mv,rfl⟩ := List.mem_map.mp hit
      have mem := Log.both (b:=d) mv
      cases e : v.owner with
      | none =>
        simp only [siteEntry,e,Option.map_none,Phase.patch] at mi eq ⊢
        obtain rfl := site_eq a m mi mem List.mem_cons_self
        exact .inl ⟨e,rfl,eq⟩
      | some o =>
        simp only [siteEntry,e,Option.map_some,Phase.patch] at mi eq ⊢
        obtain rfl := site_eq a m mi mem (owner_in e)
        exact .inr ⟨_,e,rfl,eq⟩
  rintro (⟨none_,rfl,e⟩|⟨o,mo,rfl,e⟩)
  · refine ⟨_,from_site m,?_⟩
    simpa [siteEntry,none_,Phase.patch] using e
  refine ⟨_,from_site m,?_⟩
  simpa [siteEntry,show z.owner = some o from mo,Phase.patch] using e
end GraphRows

end DCH.Unified.Merger.PhysMergerFinal.Finish
