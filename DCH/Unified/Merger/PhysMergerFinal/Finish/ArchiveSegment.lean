module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ArchiveKept
import Mathlib.Tactic

/-! Individual archive splices connect the new runs and leave unrelated archives untouched. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Unified.JoinDelete DisjointCore DisjointCoreBack
open TieBookWrapper (Heap Row Split)
open GuardWindowBridge.Schedule
open FingerTree24Mut (Step)
open scoped Classical
open _root_.DCH.Unified.Merger.PhysMergerFinal.Finish.Normal (Predecessors)
open DisjointCoreWindow.ArchivePath (Walk Both)
variable {h g : Heap} {p : Word} {l r : List ℕ}


open Indexing
namespace Previous
variable {M : Layout} {P : ℕ → Prop} {s : Segment} {j : Fin 10} {us : List Reindex.Update}
  {i a : ℕ} {f : List SiteData}

abbrev splice (a : ℕ) (r : List ℕ) (f : List SiteData) : Segment :=
  ⟨a,none,r.head?,f,[]⟩

theorem connect (run : Audit M P (splice a r f) h j us)
    (n : (f.map SiteData.addr ++ r).Nodup)
    (left : Both h (f.map SiteData.addr)) (right : Both h r)
    (safe : ∀ i ∈ f.map SiteData.addr ++ r, ¬ M.mutable i)
    (off1 : (1 : Fin 10) ≠ j) (off0 : (0 : Fin 10) ≠ j) :
    Both ((replaces (splice a r f) us).result j h) (f.map SiteData.addr ++ r) := by
  apply Previous.adjust off1 off0 a
  · apply Previous.transport left
    intro i m
    exact Retiring.Fields.of_eq ((run.only.keeps h).2 i (safe _ (List.mem_append_left _ m)))
  · apply Previous.transport right
    intro i m
    exact Retiring.Fields.of_eq ((run.only.keeps h).2 i (safe _ (List.mem_append_right _ m)))
  exact n

theorem steady (run : Audit M P (splice a r f) h j us)
    (off : i ∉ f.map SiteData.addr ++ r) (top : i ≠ a) (safe : ¬ M.mutable i) :
    ((replaces (splice a r f) us).result j h).lookup i = h.lookup i := by
  have idle : Unwritten (splice a r f) i :=
    ⟨by simp [Segment.ends],fun e => off (List.mem_append_right _ (List.mem_of_head? e)),
      fun e => off (List.mem_append_left _ (List.mem_of_head? e)),
      fun e => off (List.mem_append_left _ (List.mem_of_getLast? e)),
      fun e => top (Option.some.inj e).symm⟩
  exact (idle.keep _ _).trans ((run.only.keeps h).2 _ safe)

theorem both (run : Audit M P (splice a r f) h j us)
    (n : Both h l) (dis : List.Disjoint l (f.map SiteData.addr ++ r))
    (top : a ∉ l) (safe : ∀ i ∈ l, ¬ M.mutable i) :
    Both ((replaces (splice a r f) us).result j h) l := by
  apply Previous.transport n
  intro i m
  exact Retiring.Fields.of_eq (steady run (dis m) (by rintro rfl;exact top m) (safe _ m))

theorem pair {t : List ℕ} {p : List SiteData}
    {vs : List Reindex.Update}
    (run : Finished M P h (splice a r f) (splice a t p) us vs)
    (fa : Both h (f.map SiteData.addr)) (ra : Both h r)
    (pa : Both h (p.map SiteData.addr)) (ta : Both h t)
    (nd : (a :: ((f.map SiteData.addr ++ r) ++ (p.map SiteData.addr ++ t))).Nodup)
    (safe : ∀ i ∈ ((f.map SiteData.addr ++ r) ++ (p.map SiteData.addr ++ t)), ¬ M.mutable i) :
    let dst := siteHeap (replaces (splice a r f) us) (replaces (splice a t p) vs) h
    Both dst (f.map SiteData.addr ++ r) ∧ Both dst (p.map SiteData.addr ++ t) := by
  obtain ⟨top,bnd⟩ := List.nodup_cons.mp nd
  obtain ⟨west,east,dis⟩ := List.nodup_append.mp bnd
  have dl : List.Disjoint (f.map SiteData.addr ++ r) (p.map SiteData.addr ++ t) :=
    fun {_} m n => dis _ m _ n rfl
  have left := fun i m => safe i (List.mem_append_left _ m)
  have right := fun i m => safe i (List.mem_append_right _ m)
  have low := connect run.west west fa ra left (by decide) (by decide)
  have one := both run.west pa
    (fun {_} n m => dl m (List.mem_append_left _ n))
    (fun m => top (List.mem_append_right _ (List.mem_append_left _ m)))
    (fun _ m => right _ (List.mem_append_left _ m))
  have two := both run.west ta
    (fun {_} n m => dl m (List.mem_append_right _ n))
    (fun m => top (List.mem_append_right _ (List.mem_append_right _ m)))
    (fun _ m => right _ (List.mem_append_right _ m))
  exact ⟨both run.east low dl (fun m => top (List.mem_append_left _ m)) left,
    connect run.east east one two right (by decide) (by decide)⟩
end Previous

end DCH.Unified.Merger.PhysMergerFinal.Finish
