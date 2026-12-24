module
public import DCH.Unified.Merger.SpineCore.Reclaim
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

def plain (zs : List SiteData) := zs.filter fun z => z.owner.isNone
def ptr (zs : List SiteData) := front (zs.map SiteData.addr)

def turn (z : SiteData) (xs ys : List SiteData) :=
  if z.hi.kind = .equality then (ys,xs) else (xs,ys)

/-- A cursor can encounter owner headers anywhere in either physical stream. -/
inductive Scan : List SiteData → List SiteData → List SiteData → Prop
  | stop {ys} : Scan [] ys []
  | skip {z : SiteData} {xs ys zs} (owned : z.owner ≠ none)
      (tail : Scan xs ys zs) : Scan (z::xs) ys zs
  | take {z : SiteData} {xs ys zs} (free : z.owner = none)
      (tail : Scan (turn z xs ys).1 (turn z xs ys).2 zs) : Scan (z::xs) ys (z::zs)

variable {xs ys zs : List SiteData} {n : ℕ}

theorem scan (fuel : xs.length + ys.length ≤ n) :
    Scan xs ys (interleave n (plain xs) (plain ys)) := by
  suffices ∀ m, xs.length + ys.length ≤ m → ∀ k, xs.length + ys.length ≤ k →
      Scan xs ys (interleave k (plain xs) (plain ys)) from this n fuel n fuel
  clear fuel
  intro m
  induction m generalizing xs ys with
  | zero =>
    intro le k _
    have e : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    cases k <;> exact .stop
  | succ m ih =>
    intro le k hk
    cases xs with
    | nil => cases k <;> exact .stop
    | cons z xs =>
      rw [List.length_cons] at le hk
      by_cases f : z.owner = none
      · cases k with
        | zero => omega
        | succ k =>
          rw [show plain (z::xs) = z::plain xs by simp [plain,f],interleave]
          apply Scan.take f
          unfold turn
          split_ifs
          · exact ih (by dsimp only; omega) _ (by dsimp only; omega)
          exact ih (by dsimp only; omega) _ (by dsimp only; omega)
      rw [show plain (z::xs) = plain xs by simp [plain,f]]
      exact .skip f (ih (by omega) _ (by omega))

theorem Scan.sub (a : Scan xs ys zs) : zs ⊆ xs ++ ys := by
  induction a with
  | stop => simp
  | skip _ _ ih => exact fun _ m => .tail _ (ih m)
  | @take z xs ys zs _ _ ih =>
    intro w m
    rcases List.mem_cons.mp m with rfl|m
    · exact List.mem_cons_self
    have h := ih m
    unfold turn at h
    split at h <;> simp_all only [List.mem_append,List.mem_cons] <;> tauto

theorem Scan.unique (a : Scan xs ys zs) (nd : ((xs ++ ys).map SiteData.addr).Nodup) :
    (zs.map SiteData.addr).Nodup := by
  induction a with
  | stop => simp
  | skip _ _ ih => exact ih (List.nodup_cons.mp nd).2
  | @take z xs ys zs _ tail ih =>
    obtain ⟨off,rest⟩ := List.nodup_cons.mp nd
    have sub := tail.sub
    rw [List.map_cons,List.nodup_cons]
    refine ⟨fun m => off (List.map_subset _ ?_ m),ih ?_⟩
    · intro w m
      change w ∈ xs ++ ys
      have h := sub m
      unfold turn at h
      split at h <;> simp only [List.mem_append] at h ⊢ <;> tauto
    unfold turn
    split
    · rw [List.map_append,List.nodup_append_comm,← List.map_append];exact rest
    exact rest

structure ScanView (x : Data) : Prop where
  sub : spine x ⊆ x.archive false ++ x.archive true
  unique : ((x.archive false ++ x.archive true).map SiteData.addr).Nodup →
    ((spine x).map SiteData.addr).Nodup

theorem spine_plan (x : Data) : Scan (x.serial false) (x.serial true) (spine x) :=
  scan (by rw [(x.serial_perm false).length_eq,(x.serial_perm true).length_eq,Data.both,List.length_append])

theorem spine_scan (x : Data) : ScanView x := by
  have p := (x.serial_perm false).append (x.serial_perm true)
  have a := spine_plan x
  exact ⟨fun _ m => p.mem_iff.mp (a.sub m),fun nd => a.unique ((p.map _).nodup_iff.mpr nd)⟩

end DCH.Unified.Merger.SpineCore.Init
