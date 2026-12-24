module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ChordIds
import Mathlib.Tactic

/-! Clearance of every untouched record follows from the single
no-duplicate condition on the physical addresses. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Chord
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {x : Data} {b : Bool} {u : Cut} {z : SiteData} {pre tail : List Loc}

theorem first_id (e : first x d = some i) : i ∈ (pool x).flatMap Cut.ids :=
  (Cut.addr_sub _).subset (first_mem e)

theorem cut_id (m : i ∈ (pool x).flatMap Cut.ids) : i ∈ x.ids root :=
  List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ m))

theorem first_away (nd : (x.ids root).Nodup) (d : Bool) : first x d ≠ some root :=
  fun e => (List.nodup_cons.mp nd).1 (List.mem_append_left _ (List.mem_append_right _ (first_id e)))

theorem first_site (nd : (x.ids root).Nodup) (m : z ∈ x.archive b) (mi : i ∈ z.ids)
    (inc : vs ⊆ x.all) : Unchanged root (first x d) vs i := by
  have site : i ∈ x.both.flatMap SiteData.ids := List.mem_flatMap.mpr ⟨_,mem_both m,mi⟩
  obtain ⟨nr,all_⟩ := List.nodup_cons.mp nd
  have sep := (List.nodup_append.mp all_).2.2
  refine ⟨fun e => nr (List.mem_append_right _ (e.symm ▸ site)),fun e =>
    sep i (List.mem_append_right _ (first_id e)) i site rfl,?_⟩
  intro hit
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp hit
  exact sep _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map_of_mem (inc mv))))) _ site rfl

theorem first_clear (nd : (x.ids root).Nodup) (b d : Bool) :
    Separate root (first x d) (x.lane b) := by
  intro v m
  have addr := List.mem_map_of_mem (f:=Loc.addr) (mem_all m)
  have cache := List.mem_map_of_mem (f:=Loc.cache) (mem_all m)
  obtain ⟨nr,all_⟩ := List.nodup_cons.mp nd
  have sep := (List.nodup_append.mp (List.nodup_append.mp all_).1).2.2
  refine ⟨?_,fun e => sep _ (List.mem_append_left _ (List.mem_append_left _ addr)) _
    (first_id e) rfl,?_⟩
  · intro eq
    subst root
    exact nr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ addr))))
  intro eq
  subst root
  exact nr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ cache))))

theorem first_copy (nd : (x.ids root).Nodup) (m : u ∈ x.cuts b)
    (mi : i ∈ [u.left.cache,u.right.cache]) (inc : vs ⊆ x.all) :
    Unchanged root (first x d) vs i := by
  obtain ⟨nr,all_⟩ := List.nodup_cons.mp nd
  obtain ⟨_,cuts,sep⟩ := List.nodup_append.mp (List.nodup_append.mp all_).1
  have mu := mem_pool m
  have hit : i ∈ (pool x).flatMap Cut.ids :=
    List.mem_flatMap.mpr ⟨_,mu,List.mem_cons_of_mem _ mi⟩
  refine ⟨fun e => nr (List.mem_append_left _ (List.mem_append_right _ (e.symm ▸ hit))),?_,?_⟩
  · intro e
    obtain ⟨k,mk,eq⟩ := List.mem_map.mp (first_mem e)
    by_cases h : u = k
    · subst k
      exact (List.nodup_cons.mp ((List.nodup_flatMap.mp cuts).1 _ mu)).1 (eq ▸ mi)
    have pw : (pool x).Pairwise (fun a b : Cut => a ≠ b → List.Disjoint a.ids b.ids) :=
      (List.nodup_flatMap.mp cuts).2.imp (fun {a b} sep (_ : a ≠ b) => sep)
    let sym : Std.Symm (fun a b : Cut => a ≠ b → List.Disjoint a.ids b.ids) :=
      ⟨fun _ _ sep ne => (sep ne.symm).symm⟩
    exact List.disjoint_left.mp (pw.forall_of_forall (fun _ _ ne => (ne rfl).elim) mu mk h)
      (List.mem_cons_of_mem _ mi) (eq ▸ List.mem_cons_self)
  intro key
  obtain ⟨_,mv,rfl⟩ := List.mem_map.mp key
  exact sep _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (inc mv)))) _
    hit rfl

end DCH.Unified.Merger.PhysMergerFinal.Finish.Chord
