module
public import DCH.Unified.Merger.SpineFront.LiveLocate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open ArchivePath Extract CutList RetireQueue
variable {x : Data} {base g h out : Heap} {root : ℕ} {b : Bool}
  {rows : List (Bool × SiteData)} {zs : List SiteData}

/-- Includes all crossing owners, which have not yet been retired. -/
def remainder (x : Data) (zs : List SiteData) :=
  x.both.filter fun z => decide (z.addr ∉ zs.map SiteData.addr)

theorem plainRows (ov : SpineOverlay x g h) (kn : Seek.Known x b rows) :
    ∀ z ∈ rows.map Prod.snd, z ∈ x.both ∧ z.owner = none := by
  intro z m
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp m
  have mem := (kn _ mu).1
  have n : u.2 ∈ History.plain x u.2.polarity := by rw [←ov.streams];simp [mem]
  exact ⟨in_archive ov mem,Option.isNone_iff_eq_none.mp (List.mem_filter.mp n).2⟩

theorem partition (graph : Graph x root base) (sub : zs ⊆ x.both)
    (nd : (zs.map SiteData.addr).Nodup) :
    x.both.Perm (remainder x zs ++ zs) := by
  have all := ArchivePath.unique graph
  rw [both_eq] at all
  have dup := List.Nodup.of_map _ all
  have rest : (remainder x zs ++ zs).Nodup := by
    refine List.nodup_append.mpr ⟨dup.filter _,List.Nodup.of_map _ nd,?_⟩
    rintro z m w n rfl
    exact of_decide_eq_true (List.mem_filter.mp m).2 (List.mem_map_of_mem n)
  apply (List.perm_ext_iff_of_nodup dup rest).mpr
  intro z
  simp only [remainder,List.mem_append,List.mem_filter,decide_eq_true_eq]
  constructor
  · intro m
    by_cases hit : z.addr ∈ zs.map SiteData.addr
    · obtain ⟨w,n,eq⟩ := List.mem_map.mp hit
      exact .inr (List.inj_on_of_nodup_map all (sub n) m eq ▸ n)
    exact .inl ⟨m,hit⟩
  exact fun e => e.elim And.left (fun n => sub n)

theorem account (perm : x.both.Perm (remainder x zs ++ zs)) :
    archiveReserve (remainder x zs) + archiveReserve zs = x.reserve := by
  rw [Data.reserve,←archive_append,←archive_append]
  exact (perm.map siteReserve).sum_eq.symm

theorem fragments {is : List ℕ} (mem : ∀ i ∈ is, i ∈ out) :
    ∃ a, Fragment out a is := by
  induction is with
  | nil => exact ⟨_,Fragment.nil _⟩
  | cons i is ih =>
    obtain ⟨a,frag⟩ := ih (fun j m => mem j (.tail _ m))
    obtain ⟨_,rd⟩ := Finmap.mem_iff.mp (mem i List.mem_cons_self)
    exact ⟨_,frag.insert rd⟩

end DCH.Unified.Merger.SpineFront
