module
public import DCH.Unified.Merger.SpineBack.Refresh
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical

open DisjointCoreBack DisjointCoreFront Extract
variable {x : Data} {g h k : Heap} {ps : List Patch} {i : ℕ}
  {z : Hull.Window} {v : TieBookWrapper.Data} {xs : List Point}

theorem maskWrite (a : Mask g h ps) (i : ℕ) (j : Fin 10) (w : Word) :
    Mask (updField g (some i) j w) (updField h (some i) j w) ps := by
  refine ⟨by simp [a.keys],?_⟩
  intro y row lk
  have mem := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)
  rw [updField_keys] at mem
  obtain ⟨r,rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp mem)
  obtain ⟨u,hit,agree⟩ := a.rows _ _ rd
  simp only [updField_keys]
  by_cases e : i = y
  · subst y
    rw [updField_lookup_self _ _ rd] at lk
    obtain rfl := Option.some.inj lk
    refine ⟨_,updField_lookup_self _ _ hit,fun l => ?_⟩
    by_cases eq : l = j
    · exact .inl (by simp [eq])
    simp only [Function.update_of_ne eq]
    exact agree l
  rw [updField_lookup_ne _ _ (mt Option.some.inj e)] at lk ⊢
  obtain rfl := Option.some.inj (rd.symm.trans lk)
  exact ⟨_,hit,agree⟩

theorem hullMask (a : Mask g h ps) : Mask (z.heap v xs g) (z.heap v xs h) ps := by
  apply maskWrite
  generalize z.edges v xs = es
  induction es generalizing g h with
  | nil => exact a
  | cons e es ih => exact ih (maskWrite (maskWrite a _ _ _) _ _ _)

theorem unmasked (a : Mask g h (schedule x)) (off : i ∉ area x) : h.lookup i = g.lookup i := by
  cases eq : g.lookup i with
  | none =>
    apply Finmap.lookup_eq_none.mpr
    rw [← Finmap.mem_keys,a.keys,Finmap.mem_keys]
    exact Finmap.lookup_eq_none.mp eq
  | some r =>
    obtain ⟨q,rd,fields⟩ := a.rows _ _ eq
    rw [rd]
    refine congrArg some (funext fun j => (fields j).resolve_right ?_)
    rintro ⟨_,_,_,p,m,e,_⟩
    apply off
    rw [←e]
    simp only [schedule,List.mem_append,List.not_mem_nil,or_false] at m
    rcases m with m|m|m|m|m|m <;> exact job_area _ _ m

theorem inside (a : i ∈ area x) : i ∈ internals x := by
  simp only [area,internals,List.mem_append] at a ⊢
  tauto

theorem hullKeep (s : Skeleton x z v xs g) (a : i ∈ area x) :
    (z.heap v xs h).lookup i = h.lookup i := by
  have m := inside a
  have eq : x.bodyIds = x.all.map Loc.addr ++ internals x := by simp [Data.bodyIds,Data.ids,internals]
  have fresh : z.root ∉ x.bodyIds := by
    rw [← List.mem_toFinset,← s.inv.keys,Finmap.keys_erase];simp
  have nd := s.inv.simple
  rw [eq,List.nodup_append] at nd
  have n : i ∉ x.all.map Loc.addr := fun k => nd.2.2 _ k _ m rfl
  have ne : i ≠ z.root := fun e => fresh (by rw [eq,←e];exact List.mem_append_right _ m)
  have away : z.AwayFrom v xs i := ⟨ne,fun e k =>
    ⟨fun u => n (u.symm ▸ (s.range e k).1),fun u => n (u.symm ▸ (s.range e k).2)⟩⟩
  simpa only [Hull.Window.body,Finmap.lookup_erase_ne ne] using Hull.unaffected (h:=h) away

theorem nodeOff (s : Skeleton x z v xs g) (b : Bool) (m : i ∈ nodes x b) : i ∉ area x := by
  obtain ⟨w,n,rfl⟩ := List.mem_map.mp m
  have nd := s.inv.simple
  simp only [Data.bodyIds,Data.ids,List.tail_cons,List.nodup_append] at nd
  have hit := List.mem_map_of_mem (f:=Loc.node) (inAll n)
  have l := List.mem_append_right (x.all.map Loc.addr ++ x.all.map Loc.cache) hit
  intro a
  rcases List.mem_append.mp a with t|t
  · rcases List.mem_append.mp t with t|t
    · exact nd.1.1.2.2 _ (List.mem_append_right _ t) _ hit rfl
    exact nd.1.2.2 _ l _ t rfl
  exact nd.2.2 _ (List.mem_append_left _ l) _ t rfl

end DCH.Unified.Merger.SpineBack
