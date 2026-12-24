module
public import DCH.Unified.Merger.TwoPhaseEngine.EngineBanks
public import DCH.Unified.Merger.TwoPhaseEngine.ThreadLoad
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical


open SpineCore.Init
namespace Publish

variable {s : State} {base g frame : Heap} {sta edit : List SiteData}
  {ps : List SpineCore.Patch}

theorem feed (sp : Split s.heap g frame) (rows : Refine.StackRows s.heap sta)
    (data : ∀ z ∈ sta, z.addr ∈ g ∧ Clean g z ∧ ⟨z.addr,7,8⟩ ∈ ps) :
    Feed g ps sta := by
  induction sta with
  | nil => trivial
  | cons z zs ih =>
    obtain ⟨⟨p,row⟩,tail⟩ := rows
    obtain ⟨key,clean,patch⟩ := data z List.mem_cons_self
    rw [sp.eq,Finmap.lookup_union_left key] at row
    exact ⟨⟨⟨p,row⟩,clean.high,fun _ => patch⟩,ih tail (fun z m => data z (.tail _ m))⟩

structure Retained (s : State) (base frame : Heap) (sta : List SiteData) : Prop where
  head : saved s (cell 31) = ptr sta
  stack : Refine.StackRows s.heap sta
  distinct : (sta.flatMap SiteData.ids).Nodup
  rows : ∃ g, Split base g frame ∧ g.keys = (sta.flatMap SiteData.ids).toFinset ∧
    ∀ z ∈ sta, Clean g z

theorem Retained.combine (left : Retained s base frame sta) (right : ClosedFeed base s edit) :
    ∃ g, Split s.heap g frame ∧ ((sta ++ edit).flatMap SiteData.ids).Nodup ∧
      g.keys = ((sta ++ edit).flatMap SiteData.ids).toFinset ∧
      (∀ z ∈ sta ++ edit, Clean g z) ∧ Feed g (changes sta edit) sta ∧ Feed g (changes sta edit) edit := by
  obtain ⟨a,one,ka,ca⟩ := left.rows
  obtain ⟨b,two,kb,cb⟩ := right.rows
  rw [one.eq] at two
  obtain ⟨ab,bf⟩ := rows_disjoint_union_right.mp two.sep
  have split : Split s.heap (b ∪ a) frame := ⟨by rw [two.eq,Finmap.union_assoc],
    rows_disjoint_union_left.mpr ⟨bf,one.sep⟩⟩
  have keys : (b ∪ a).keys = ((sta ++ edit).flatMap SiteData.ids).toFinset := by
    rw [Finmap.keys_union,kb,ka,List.flatMap_append,List.toFinset_append,Finset.union_comm]
  have clean (z) (m : z ∈ sta ++ edit) : Clean (b ∪ a) z := by
    rcases List.mem_append.mp m with h|h
    · exact (ca _ h).mono (fun _ _ lk => (swapSplit (show Split (b ∪ a) b a from ⟨rfl,ab⟩)).read lk)
    exact (cb _ h).mono (fun _ _ lk => (show Split (b ∪ a) b a from ⟨rfl,ab⟩).read lk)
  have data (z) (m : z ∈ sta ++ edit) : z.addr ∈ b ∪ a ∧ Clean (b ∪ a) z ∧
      (⟨z.addr,7,8⟩ : SpineCore.Patch) ∈ changes sta edit := by
    obtain ⟨_,_,row⟩ := (clean z m).header
    exact ⟨Finmap.mem_of_lookup_eq_some row,clean z m,List.mem_map.mpr ⟨z,m,rfl⟩⟩
  refine ⟨_,split,?_,keys,clean,feed split left.stack (fun _ m => data _ (List.mem_append_left _ m)),
    feed split right.stack (fun _ m => data _ (List.mem_append_right _ m))⟩
  rw [List.flatMap_append,List.nodup_append]
  refine ⟨left.distinct,right.distinct,?_⟩
  intro i mem j other eq
  subst j
  exact ab _ (Finmap.mem_keys.mp (kb.symm ▸ List.mem_toFinset.mpr other))
    (Finmap.mem_keys.mp (ka.symm ▸ List.mem_toFinset.mpr mem))

end Publish

end DCH.Unified.Merger.TwoPhaseEngine
