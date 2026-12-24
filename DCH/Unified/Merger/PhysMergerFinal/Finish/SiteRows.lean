module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SiteCurrent
import Mathlib.Tactic

/-! Erasing the temporary overlay restores the owner and leaves all bound, line and splitter records unchanged. -/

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

open Indexing TwoPhaseEngine
variable (nd : x.bodyIds.Nodup) (m : z ∈ x.both)

include nd m
theorem site_lookup (lk : h.lookup i = some r) (mi : i ∈ z.ids) :
    (body x h).lookup i = some (fun j => if siteField z i j then .nil else r j) := by
  have hit := site_key m mi
  have member : i ∈ x.bodyIds := List.mem_append_right _ hit
  have off : i ∉ x.all.map Loc.addr := fun n => (List.nodup_append.mp nd).2.2
    _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ n))) _ hit rfl
  rw [body,mapped_read _ member lk,stripped,ite_eq_right off]
  exact congrArg some (funext fun j => by simp only [rewind,site_port nd m mi])

omit nd m in
def records (z : SiteData) :=
  [z.lo.addr,z.hi.addr] ++ (z.lo.line.map Line.addr).toList ++
    (z.hi.line.map Line.addr).toList

omit nd m in
theorem ids_shape (z : SiteData) :
    z.ids = z.addr :: ((records z ++ (z.owner.map OwnerRec.addr).toList) ++ z.storage.keys.toList) := by
  simp [SiteData.ids,records]

theorem resources (lk : h.lookup i = some r)
    (key : i ∈ records z ∨ i ∈ z.storage.keys) : (body x h).lookup i = some r := by
  have unique := local_unique nd m
  rw [ids_shape] at unique
  obtain ⟨fresh,span⟩ := List.nodup_cons.mp unique
  have hit : i ∈ (records z ++ (z.owner.map OwnerRec.addr).toList) ++ z.storage.keys.toList :=
    key.elim (fun v => List.mem_append_left _ (List.mem_append_left _ v))
      (fun v => List.mem_append_right _ (Finset.mem_toList.mpr v))
  have away (j) : ¬ siteField z i j := by
    rintro (⟨_,rfl,_⟩|⟨o,mo,rfl,_⟩)
    · exact fresh hit
    have own : o.addr ∈ (z.owner.map OwnerRec.addr).toList := by
      rw [show z.owner = some o from mo]
      simp
    rcases key with forw|tail
    · exact (List.nodup_append.mp (List.nodup_append.mp span).1).2.2 _ forw _ own rfl
    exact (List.nodup_append.mp span).2.2 _ (List.mem_append_right _ own)
      _ (Finset.mem_toList.mpr tail) rfl
  rw [site_lookup nd m lk (by rw [ids_shape];exact List.mem_cons_of_mem _ hit)]
  simp [away]

theorem owner_read (live : Concrete h z) (mo : o ∈ z.owner) :
    (body x h).lookup o.addr = some (ownerRow o z.addr) := by
  obtain ⟨r,lk,eq⟩ := live.own o mo
  rw [site_lookup nd m lk (owner_in mo)]
  apply congrArg some
  funext j
  by_cases near : j = 6 ∨ j = 7
  · rw [ite_eq_left (.inr ⟨_,mo,rfl,near⟩)]
    rcases near with rfl|rfl <;> rfl
  rw [ite_eq_right]
  · exact eq _ (fun e => near (.inl e)) (fun e => near (.inr e))
  rintro (⟨empty,_⟩|⟨_,_,_,pos⟩)
  · have mem : z.owner = some o := mo
    rw [empty] at mem
    contradiction
  exact near pos
end GraphRows

end DCH.Unified.Merger.PhysMergerFinal.Finish
