module
public import DCH.Unified.Merger.DisjointCoreCreate.AnchorPlace
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open MergerInit SymbolicCreate Archive
namespace Anchors

variable {xs ys : List Loc} {t : Params} {gs hs : List SymGap} {lo hi : SymX}

theorem Placed.append (a : Placed xs ys t gs) (b : Placed xs ys t hs)
    (between : ∀ g ∈ gs, ∀ h ∈ hs, ordered t g h) : Placed xs ys t (gs++hs) := by
  refine ⟨?_,List.pairwise_append.mpr ⟨a.order,b.order,between⟩,?_⟩
  · intro g m;exact (List.mem_append.mp m).elim (a.width g) (b.width g)
  intro g m;exact (List.mem_append.mp m).elim (a.ends g) (b.ends g)

theorem partition (ms : List Marker) (l : Located xs ys lo) (r : Located xs ys hi)
    (w : lo.evalX t < hi.evalX t)
    (live : ∀ m ∈ ms, Interior xs m.origin ∧ lo.evalX t < m.origin.evalX t ∧
      m.origin.evalX t < hi.evalX t)
    (ord : ms.Pairwise (fun p q => p.origin.evalX t < q.origin.evalX t)) :
    Placed xs ys t (Archive.split lo hi ms) ∧
    ∀ g ∈ Archive.split lo hi ms, lo.evalX t ≤ g.lo.evalX t ∧ g.hi.evalX t ≤ hi.evalX t := by
  induction ms generalizing lo with
  | nil =>
    exact ⟨⟨by simp [Archive.split,lt,w],by simp [Archive.split],
      by simp [Archive.split,l,r]⟩,by simp [Archive.split]⟩
  | cons m ms ih =>
    obtain ⟨ok,a,b⟩ := live m List.mem_cons_self
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp ord
    obtain ⟨tail,bounds⟩ := ih (.inr ok) b (by
      intro n mem
      obtain ⟨i,_,u⟩ := live _ (.tail m mem)
      exact ⟨i,first n mem,u⟩) rest
    rw [Archive.split]
    refine ⟨⟨?_,List.pairwise_cons.mpr ⟨fun g mem => (bounds g mem).1,tail.order⟩,?_⟩,?_⟩
    · rintro g mem
      rcases List.mem_cons.mp mem with rfl|h
      · exact a
      exact tail.width _ h
    · intro g mem
      rcases List.mem_cons.mp mem with rfl|h
      · exact ⟨l,.inr ok⟩
      exact tail.ends _ h
    intro g mem
    rcases List.mem_cons.mp mem with rfl|h
    · exact ⟨le_rfl,b.le⟩
    exact ⟨a.le.trans (bounds _ h).1,(bounds _ h).2⟩

theorem windows_order {bs : List ColumnBand}
    (w : List.Forall₂ (Span t) gs bs)
    (o : bs.Pairwise (fun p q => p.2 ≤ q.1))
    (valid : ∀ b ∈ bs, b.1 < b.2) : gs.Pairwise (ordered t) ∧ ∀ g ∈ gs, lt t g := by
  have eq : gs.map (fun g => g.eval t) = bs := by
    clear o valid
    induction w with
    | nil => rfl
    | cons a _ ih => rw [List.map_cons,a.2,ih]
  subst bs
  rw [List.pairwise_map] at o
  exact ⟨o,fun g m => valid (g.eval t) (List.mem_map_of_mem (f:=fun g => g.eval t) m)⟩

end Anchors
end DCH.Unified.Merger.DisjointCoreCreate
