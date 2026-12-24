module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SiteMask
public import DCH.Unified.Merger.PhysMergerFinal.Finish.KeptHeaders
import Mathlib.Tactic

/-! Headers of owned sites have no spine links. Only their owner's two overlay fields can be stale. -/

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

open SpineCore.Extract
variable {l n t : List ℕ} {base : Heap} {u v : Word}

def Clear (h : Heap) (z : SiteData) :=
  z.owner ≠ none → ∀ r, h.lookup z.addr = some r → r 7 = .nil ∧ r 8 = .nil

def Own (h : Heap) (z : SiteData) :=
  ∀ o ∈ z.owner, ∃ row, h.lookup o.addr = some row ∧
    ∀ j : Fin 10, j ≠ 6 → j ≠ 7 → row j = (ownerRow o z.addr false) j

theorem body_unique (a : Graph x root base) : x.bodyIds.Nodup :=
  (List.nodup_cons.mp a.unique).2

theorem clear_port (nd : x.bodyIds.Nodup) (mz : z ∈ x.both) (own : z.owner ≠ none) :
    ¬ port x z.addr j := by
  have sole : z.ids.Nodup := (List.nodup_flatMap.mp (List.nodup_append.mp nd).2.1).1 _ mz
  rintro m
  rcases (site_port nd mz List.mem_cons_self).mp m with ⟨bad,_⟩|⟨o,mo,e,_⟩
  · exact own bad
  exact (List.nodup_cons.mp sole).1 (by
    change z.addr ∈ z.ids.tail
    rw [e]
    simp [SiteData.ids,show z.owner = some o from mo])

theorem clear_initial (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h)
    (mz : z ∈ x.both) : Clear h z := by
  intro own row lk
  obtain ⟨p,q,rd⟩ := (Scrubbing.site_old live.graph mz).1
  have pos := site_key mz (i:=z.addr) List.mem_cons_self
  have rd' := ViewPlacement.internal live.graph live.placed (.inr pos) rd
  obtain ⟨_,r,same⟩ := ov.rows _ _ rd'
  cases Option.some.inj (r.symm.trans lk)
  have eq (j) := (same j).resolve_right (fun m =>
    clear_port (body_unique live.graph) mz own (j:=j) m.2.2.2)
  exact ⟨eq 7,eq 8⟩

theorem own_initial (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h)
    (mz : z ∈ x.both) : Own h z := by
  intro o mo
  obtain ⟨d,m⟩ := Log.group mz
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  obtain ⟨_,_,_,_,guard⟩ := (live.graph.resident d).rows _ hi
  have pos := site_key mz (owner_in mo)
  have rd := ViewPlacement.internal live.graph live.placed (.inr pos) (guard o mo).1
  obtain ⟨row,lk,ok⟩ := ov.rows _ _ rd
  refine ⟨_,lk,?_⟩
  intro j ne nf
  apply (ok j).resolve_right
  intro e
  have hit := (site_port (body_unique live.graph) mz (owner_in mo)).mp (show port x o.addr j from e.2.2.2)
  rcases hit with ⟨none_,_⟩|⟨_,_,_,h⟩
  · have mem : _ = some o := mo
    rw [none_] at mem
    contradiction
  exact h.elim ne nf

private theorem spine_free {ss f t : List SiteData} (a : Init.Scan ss f t) (m : z ∈ t) :
    z.owner = none := by
  induction a with
  | stop => contradiction
  | skip _ _ ih => exact ih m
  | take free _ ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact free
    exact ih m

theorem clear_gap (old : Clear h z) (nd : x.bodyIds.Nodup) (mz : z ∈ x.both)
    (eq : addresses x = l ++ (n ++ t)) : Clear (gap h l t) z := by
  intro own row lk
  have no : z.addr ∉ addresses x := by
    rintro hit
    obtain ⟨y,my,e⟩ := List.mem_map.mp hit
    have same := site_eq nd mz (i:=z.addr) List.mem_cons_self ((Init.spine_scan x).sub my)
      (e ▸ (show y.addr ∈ y.ids from List.mem_cons_self))
    have plan : Init.Scan (x.serial false) (x.serial true) (spine x) :=
      Init.scan (by rw [(x.serial_perm false).length_eq,(x.serial_perm true).length_eq,
        Data.both,List.length_append])
    exact own (same ▸ spine_free plan my)
  rw [eq] at no
  rw [gap,updField_lookup_ne _ _ (fun e => no
    (List.mem_append_right _ (List.mem_append_right _ (List.mem_of_head? e)))),
    updField_lookup_ne _ _ (fun e => no (List.mem_append_left _ (List.mem_of_getLast? e)))] at lk
  exact old own _ lk
end GraphRows

end DCH.Unified.Merger.PhysMergerFinal.Finish
