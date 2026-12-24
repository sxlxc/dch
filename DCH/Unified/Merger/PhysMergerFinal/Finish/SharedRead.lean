module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutDeck
public import DCH.Unified.Merger.PhysMergerFinal.BackChain.Stages
import Mathlib.Tactic

/-! The second shortcut renewal can share its root with the first.
All persistent reads of its scratch lists inspect fields zero through
four. Mark retirement also inspects field seven. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate MergerBands SymbolicCreate
open TieBookWrapper (Heap Row Split)
open BackChain Retiring
open scoped Classical
namespace Shared
variable {h g f a b : Heap} {i : ℕ} {vs : List Loc} {p : Slab.Plan}

abbrev inspected (j : Fin 10) := j.val < 5 ∨ j = 7

def Reads (h g : Heap) := ∀ i, Fields h g i inspected

namespace Reads

theorem union (a : Heap) (keep : Reads h g) : Reads (a ∪ h) (a ∪ g) := by
  intro i
  by_cases m : i ∈ a
  · exact .of_eq (by rw [Finmap.lookup_union_left m,Finmap.lookup_union_left m])
  intro row rd
  rw [Finmap.lookup_union_right m] at rd
  obtain ⟨_,lk,fields⟩ := keep _ _ rd
  exact ⟨_,(Finmap.lookup_union_right m).trans lk,fields⟩

theorem keys (keep : Reads h g) : h.keys ⊆ g.keys := by
  intro i m
  obtain ⟨r,rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp m)
  obtain ⟨_,lk,_⟩ := keep _ _ rd
  exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)

theorem live (keep : Reads h g) {o : Option ℕ} (old : Live h o) : Live g o :=
  fun i e => keep.keys (old i e)

theorem point (keep : Reads h g) {v : PerturbCmp.TaggedPoint}
    (pt : TaggedPointRow h i v) : TaggedPointRow g i v := by
  obtain ⟨_,rd,x,y,z⟩ := pt
  obtain ⟨_,lk,eq⟩ := keep _ _ rd
  exact ⟨_,lk,(eq 0 (by decide)).trans x,(eq 1 (by decide)).trans y,
    (eq 2 (by decide)).trans z⟩

theorem shortcut (keep : Reads h g) {c : SymShortcut}
    (sc : SymShortcutRow h i c) : SymShortcutRow g i c := by
  obtain ⟨_,_,_,rd,l,r,x,y⟩ := sc
  obtain ⟨_,lk,eq⟩ := keep _ _ rd
  exact ⟨_,_,_,lk,(eq 0 (by decide)).trans l,(eq 1 (by decide)).trans r,keep.point x,keep.point y⟩

theorem coord (keep : Reads h g) {c : SymX} (x : SymXRow h i c) : SymXRow g i c := by
  cases c with
  | point v =>
    obtain ⟨_,_,rd,tag,ptr,pt⟩ := x
    obtain ⟨_,lk,eq⟩ := keep _ _ rd
    exact ⟨_,_,lk,(eq 0 (by decide)).trans tag,(eq 1 (by decide)).trans ptr,keep.point pt⟩
  | meet _ _ _ _ =>
    obtain ⟨_,_,_,_,_,rd,tag,p,q,r,s,l,m,n,o⟩ := x
    obtain ⟨_,lk,eq⟩ := keep _ _ rd
    exact ⟨_,_,_,_,_,lk,(eq 0 (by decide)).trans tag,(eq 1 (by decide)).trans p,
      (eq 2 (by decide)).trans q,(eq 3 (by decide)).trans r,(eq 4 (by decide)).trans s,
      keep.point l,keep.point m,keep.point n,keep.point o⟩

theorem points (keep : Reads h g) {ls ids} (cells : PtCells h (a ∪ h) ls ids) :
    PtCells g (a ∪ g) ls ids := by
  induction ls generalizing ids with
  | nil => cases ids <;> exact cells
  | cons v vs ih =>
    cases ids with
    | nil => contradiction
    | cons i ids =>
      obtain ⟨⟨_,_,rd,tag,ptr,n,pt⟩,more⟩ := cells
      obtain ⟨_,lk,eq⟩ := keep.union a _ _ rd
      exact ⟨⟨_,_,lk,(eq 0 (by decide)).trans tag,(eq 1 (by decide)).trans ptr,
        (eq 2 (by decide)).trans n,keep.point pt⟩,ih more⟩

theorem guards (keep : Reads h g) {ls ids} (cells : GuardCells h (a ∪ h) ls ids) :
    GuardCells g (a ∪ g) ls ids := by
  induction ls generalizing ids with
  | nil => cases ids <;> exact cells
  | cons v vs ih =>
    cases ids with
    | nil => contradiction
    | cons i ids =>
      obtain ⟨⟨_,_,_,_,rd,c,l,r,n,tag,x,y⟩,more⟩ := cells
      obtain ⟨_,lk,eq⟩ := keep.union a _ _ rd
      exact ⟨⟨_,_,_,_,lk,(eq 0 (by decide)).trans c,(eq 1 (by decide)).trans l,
        (eq 2 (by decide)).trans r,(eq 3 (by decide)).trans n,
        keep.shortcut tag,keep.coord x,keep.coord y⟩,ih more⟩

theorem gaps (keep : Reads h g) {ls ids} (cells : GapCells h (a ∪ h) ls ids) :
    GapCells g (a ∪ g) ls ids := by
  induction ls generalizing ids with
  | nil => cases ids <;> exact cells
  | cons v vs ih =>
    cases ids with
    | nil => contradiction
    | cons i ids =>
      obtain ⟨⟨_,_,_,rd,l,r,n,x,y⟩,more⟩ := cells
      obtain ⟨_,lk,eq⟩ := keep.union a _ _ rd
      exact ⟨⟨_,_,_,lk,(eq 0 (by decide)).trans l,(eq 1 (by decide)).trans r,
        (eq 2 (by decide)).trans n,keep.coord x,keep.coord y⟩,ih more⟩

theorem path (keep : Reads h g) (route : Cuts.path h vs) : Cuts.path g vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
    obtain ⟨⟨_,rd,n,k⟩,pt,more⟩ := route
    obtain ⟨_,lk,eq⟩ := keep _ _ rd
    exact ⟨⟨_,lk,(eq 1 (by decide)).trans n,(eq 2 (by decide)).trans k⟩,keep.point pt,ih more⟩

theorem marks (keep : Reads h g) {old fresh} (route : Cuts.path h vs)
    (mark : Slab.MarksReady h old vs fresh) : Slab.MarksReady g old vs fresh := by
  intro v mv row rd
  obtain ⟨r,lk⟩ := Finmap.mem_iff.mp (Slab.path_live route v mv)
  obtain ⟨_,hit,eq⟩ := keep _ _ lk
  cases Option.some.inj (rd.symm.trans hit)
  rw [eq 7 (by decide)]
  rcases mark v mv r lk with nil | ⟨j,ptr,dead | ⟨⟨_,target,tag⟩,away⟩⟩
  · exact .inl nil
  · exact .inr ⟨j,ptr,.inl dead⟩
  obtain ⟨_,live_,same⟩ := keep _ _ target
  exact .inr ⟨j,ptr,.inr ⟨⟨_,live_,fun e => tag ((same 3 (by decide)).symm.trans e)⟩,away⟩⟩

end Reads
end Shared
end DCH.Unified.Merger.PhysMergerFinal.Finish
