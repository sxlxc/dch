module
public import DCH.Unified.Merger.SpineBack.Handoff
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
variable {x : Data} {g h k : Heap} {i : ℕ} {w : Window} {ls : List Loc}
  {z : Hull.Window} {v : TieBookWrapper.Data} {xs : List Point}

theorem dirtySub (lanes : ∀ d, x.lane d = (w.cuts d).full)
    (path : ∀ d, Track x d (w.clipped d) (w.stop d)) : w.touched ⊆ x.all := by
  have sub (d) : w.dirty d ⊆ x.all := by
    intro u m
    apply inAll (b:=d)
    rcases List.mem_append.mp (w.localPins d m) with hit|hit
    · exact (path d).sub.subset (List.mem_append_left _ hit)
    simp [lanes,Slice.full,hit]
  exact fun _ n => (List.mem_append.mp n).elim (fun m => sub false m) (fun m => sub true m)

theorem readLow (m : Mask g (Wipe.wipe h ls) (schedule x)) : Hull.Low g h := by
  intro i r lk
  obtain ⟨t,rd,e⟩ := m.read lk
  clear m lk
  induction ls generalizing h with
  | nil => exact ⟨_,rd,e⟩
  | cons u us ih =>
    obtain ⟨s,at_,lo⟩ := ih (h:=updField h (some u.cache) 8 .nil) rd
    by_cases eq : u.cache = i
    · subst i
      have key := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some at_)
      rw [updField_keys] at key
      obtain ⟨_,old⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp key)
      rw [updField_lookup_self _ _ old] at at_
      obtain rfl := Option.some.inj at_
      exact ⟨_,old,fun j le => (Function.update_of_ne (show j ≠ 8 by omega) ..).symm.trans (lo j le)⟩
    rw [updField_lookup_ne _ _ (mt Option.some.inj eq)] at at_
    exact ⟨_,at_,lo⟩

private theorem localUpdate (lk : g.lookup i = h.lookup i) (a : ℕ) (j : Fin 10) (b : Word) :
    (updField g (some a) j b).lookup i = (updField h (some a) j b).lookup i := by
  by_cases e : a = i
  · subst a
    cases hit : h.lookup i with
    | none => simp [updField,lk,hit]
    | some row => rw [updField_lookup_self _ _ (lk.trans hit),updField_lookup_self _ _ hit]
  rw [updField_lookup_ne _ _ (mt Option.some.inj e),updField_lookup_ne _ _ (mt Option.some.inj e),lk]

theorem commute (sk : Skeleton x z v xs g) (sub : ls ⊆ x.all) :
    Wipe.wipe (z.heap v xs h) ls = z.heap v xs (Wipe.wipe h ls) := by
  apply Finmap.ext_lookup
  intro i
  by_cases n : i ∈ ls.map Loc.cache
  · obtain ⟨u,m,rfl⟩ := List.mem_map.mp n
    have eq := hullKeep (h:=h) sk (areaCache (sub m))
    rw [hullKeep (h:=Wipe.wipe h ls) sk (areaCache (sub m))]
    clear sub m n
    generalize z.heap v xs h = k at eq ⊢
    induction ls generalizing h k with
    | nil => exact eq
    | cons a l ih => apply ih;exact (localUpdate eq a.cache 8 .nil)
  rw [Wipe.off n]
  have eq := (Wipe.off (h:=h) n).symm
  generalize Wipe.wipe h ls = k at eq ⊢
  apply localUpdate
  generalize z.edges v xs = es
  induction es generalizing h k with
  | nil => exact eq
  | cons a l ih => apply ih;exact (localUpdate (localUpdate eq _ _ _) _ _ _)

end DCH.Unified.Merger.SpineBack
