module
public import DCH.Unified.Merger.DisjointCoreCreate.BuildCells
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

open Bridge Back
namespace Find

variable {t : Params} {xs : List Loc} {a b p q : Loc} {x : Data} {I J : Inputs}

theorem before (ord : Sorted t xs) (e : Consecutive xs p q)
    (m : a ∈ xs) (h : X t a < X t q) : X t a ≤ X t p := by
  obtain ⟨l,r,rfl⟩ := e
  obtain ⟨_,tail,cross⟩ := List.pairwise_append.mp ord
  rcases List.mem_append.mp m with w|w
  · exact (cross a w _ List.mem_cons_self).le
  rcases List.mem_cons.mp w with rfl|w
  · exact le_rfl
  rcases List.mem_cons.mp w with rfl|w
  · exact (lt_irrefl _ h).elim
  exact (h.asymm ((List.pairwise_cons.mp (List.pairwise_cons.mp tail).2).1 _ w)).elim

theorem after_ (ord : Sorted t xs) (e : Consecutive xs p q)
    (m : a ∈ xs) (h : X t p < X t a) : X t q ≤ X t a :=
  le_of_not_gt fun bad => h.not_ge (before ord e m bad)

theorem forward (ord : Sorted t xs) (m : a ∈ xs) (n : b ∈ xs) (h : X t a < X t b) :
    ∃ v, Consecutive xs a v := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem m
  cases r with
  | cons v vs => exact ⟨v,l,vs,rfl⟩
  | nil =>
    rcases List.mem_append.mp n with k|k
    · exact (h.asymm ((List.pairwise_append.mp ord).2.2 _ k _ List.mem_cons_self)).elim
    exact (h.ne (by rw [List.mem_singleton.mp k])).elim

theorem backward (ord : Sorted t xs) (m : a ∈ xs) (n : b ∈ xs) (h : X t a < X t b) :
    ∃ v, Consecutive xs v b := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem n
  by_cases e : l = []
  · subst l
    rw [List.nil_append,List.mem_cons] at m
    rcases m with rfl|k
    · exact (lt_irrefl _ h).elim
    exact (h.asymm ((List.pairwise_cons.mp ord).1 _ k)).elim
  have eq := congrArg (fun u => u ++ b::r) (List.dropLast_append_getLast e)
  exact ⟨l.getLast e,l.dropLast,r,by simpa using eq.symm⟩

theorem unique (ord : Sorted t xs) (m : a ∈ xs) (n : b ∈ xs) (h : X t a = X t b) : a = b := by
  have nd : (xs.map (X t)).Nodup := by
    rw [List.Nodup,List.pairwise_map];exact ord.imp (fun lt => lt.ne)
  exact List.inj_on_of_nodup_map nd m n h

theorem lt (pr : Projection x I J t) {d} (a : Consecutive (x.lane d) p q) : X t p < X t q :=
  (a.eval (pr.chain d)).2.2.1

def rank (J : Inputs) (t : Params) (v : Loc) := Archive.beforeCount J.points (X t v)

theorem mono (J : Inputs) (h : X t a ≤ X t b) : rank J t a ≤ rank J t b :=
  Archive.before_mono _ h

theorem strict (pr : Projection x I J t) (n : b ∈ x.all) (h : X t a < X t b) :
    rank J t a < rank J t b := by
  have mem := pr.member n
  have m : b.eval t ∈ J.points := by
    cases e : b.side
    · rw [e] at mem;exact Finset.mem_union_left _ mem
    rw [e] at mem;exact Finset.mem_union_right _ mem
  have eq := Archive.column_count J.points h.le
  have pos : 1 ≤ ArchiveSpace.columns J.points (X t a) (X t b) := ArchiveSpace.occupied m h
  unfold rank
  omega

end Find
end DCH.Unified.Merger.DisjointCoreCreate
