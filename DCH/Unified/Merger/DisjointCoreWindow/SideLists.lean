module
public import DCH.Unified.Merger.DisjointCoreWindow.CursorHandoff
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace SideQueue

open Cursor (keys)
open Handoff (flags)

def reset (z : SiteData) : SiteData := {z with leftUsed := false, rightUsed := false}

def side (zs : List SiteData) (d : Bool) : List SiteData :=
  (zs.filter fun z => z.polarity == d).map reset

variable {zs : List SiteData} {z : SiteData} {d : Bool}

theorem mem_side : z ∈ side zs d ↔ ∃ y ∈ zs, y.polarity = d ∧ reset y = z := by
  simp [side,and_assoc]

theorem side_cons (z : SiteData) (zs : List SiteData) (d : Bool) :
    side (z::zs) d = if z.polarity = d then reset z :: side zs d else side zs d := by
  by_cases e : z.polarity = d <;> simp [side,e]

theorem side_perm (zs : List SiteData) :
    (side zs false ++ side zs true).Perm (zs.map reset) := by
  induction zs with
  | nil => exact .nil
  | cons z zs ih =>
    rw [side_cons,side_cons,List.map_cons]
    cases z.polarity
    · simpa using ih.cons (reset z)
    simpa using (List.perm_middle (a:=reset z) (l₁:=side zs false) (l₂:=side zs true)).trans
      (ih.cons (reset z))

theorem side_card (zs : List SiteData) :
    (side zs false).length + (side zs true).length = zs.length := by
  simpa using (side_perm zs).length_eq

theorem side_reserve (zs : List SiteData) :
    archiveReserve (side zs false) + archiveReserve (side zs true) = archiveReserve zs := by
  have eq := ((side_perm zs).map siteReserve).sum_eq
  rw [List.map_append,List.sum_append,List.map_map] at eq
  exact eq

theorem uniform (m : z ∈ side zs d) : z.polarity = d ∧ z.leftUsed = false ∧ z.rightUsed = false := by
  obtain ⟨_,_,e,rfl⟩ := mem_side.mp m
  exact ⟨e,rfl,rfl⟩

theorem same_flags (d : Bool) (zs : List SiteData) :
    ∀ y ∈ side zs d, ∀ z ∈ side zs d, flags y = flags z := by
  intro y my z mz
  obtain ⟨a,b,c⟩ := uniform my
  obtain ⟨i,j,k⟩ := uniform mz
  simp only [flags,SiteData.flags,a,b,c,i,j,k]

theorem subkeys {i : ℕ} (m : i ∈ (side zs d).flatMap keys) : i ∈ zs.flatMap keys := by
  obtain ⟨z,mz,hit⟩ := List.mem_flatMap.mp m
  obtain ⟨y,my,_,rfl⟩ := mem_side.mp mz
  exact List.mem_flatMap.mpr ⟨y,my,hit⟩

theorem disjoint_keys (nd : (zs.flatMap keys).Nodup) :
    (((side zs false).flatMap keys) ++ ((side zs true).flatMap keys)).Nodup := by
  rw [← List.flatMap_append,((side_perm zs).flatMap_right keys).nodup_iff,List.flatMap_map]
  exact nd

theorem id_perm (zs : List SiteData) :
    ((side zs false).map SiteData.addr ++ (side zs true).map SiteData.addr).Perm
      (zs.map SiteData.addr) := by
  rw [← List.map_append]
  have perm := (side_perm zs).map SiteData.addr
  rw [List.map_map] at perm
  exact perm

theorem heads_incompatible {t : Store R_win 10} (l : Handoff.HeadFlags t (side zs false))
    (r : Handoff.HeadFlags t (side zs true)) :
    side zs false = [] ∨ side zs true = [] := by
  by_contra! ne
  obtain ⟨y,my⟩ := List.exists_mem_of_ne_nil _ ne.1
  obtain ⟨z,mz⟩ := List.exists_mem_of_ne_nil _ ne.2
  have e := Handoff.same_polarity (y:=y) (z:=z)
    (((l.all_iff.mpr (same_flags _ _)) y my).1.symm.trans ((r.all_iff.mpr (same_flags _ _)) z mz).1)
  rw [(uniform my).1,(uniform mz).1] at e
  contradiction

end SideQueue
end DCH.Unified.Merger.DisjointCoreWindow
