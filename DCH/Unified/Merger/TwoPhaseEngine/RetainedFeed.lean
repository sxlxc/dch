module
public import DCH.Unified.Merger.TwoPhaseEngine.CandidateJobs
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical


open Fusion
namespace Second
variable {base g frame h : Heap} {sta edit : List SiteData} {v t : State} {w : Word}

private theorem move_stack (rows : Refine.StackRows g sta)
    (keep : ∀ z ∈ sta, h.lookup z.addr = g.lookup z.addr) : Refine.StackRows h sta := by
  induction sta with
  | nil => trivial
  | cons z zs ih =>
    obtain ⟨⟨p,head⟩,tail⟩ := rows
    exact ⟨⟨p,(keep _ List.mem_cons_self).trans head⟩,ih tail (fun _ m => keep _ (.tail _ m))⟩

private theorem retained_rows (held : Retained base .nil g w sta) : Refine.StackRows g sta := by
  induction held with
  | nil => trivial
  | @cons g prev xs z p tail _ fresh ih =>
    refine ⟨⟨p,by rw [Refine.stackHead,←tail.rows.2.1];exact Finmap.lookup_insert _⟩,move_stack ih ?_⟩
    intro y m
    obtain ⟨_,_,row⟩ := (tail.rows.2.2 y m).header
    exact Finmap.lookup_insert_of_ne _ (fun e => fresh (e ▸ Finmap.mem_of_lookup_eq_some row))

/-- Cell 31 and every next link originate in the pack loop. The choice
of which payload rows belong to the frame does not affect those links. -/
structure SavedFeed (frame : Heap) (t : State) (sta : List SiteData) : Prop where
  head : saved t (cell 31) = front (sta.map SiteData.addr)
  restore : ∀ g f, Split frame g f → g.keys = (sta.flatMap SiteData.ids).toFinset →
    Refine.StackRows t.heap sta ∧ ∀ z ∈ sta, Clean g z

theorem save_feed {b : Bool} {ys : List SiteData} {o : Heap}
    (held : Retained base .nil g (saved v (cell 31)) sta)
    (pushed : Pushed b g .nil v.heap ys)
    (pre : Split v.heap o frame) (fixed : Refine.Fixed v t) (end_ : ClosedFeed frame t edit) :
    SavedFeed frame t sta := by
  obtain ⟨out,after,_,_⟩ := end_.rows
  refine ⟨(fixed _ (by decide)).trans held.rows.2.1,?_⟩
  intro a f cut keys
  have mem (z) (m : z ∈ sta) (i) (h : i ∈ z.ids) : i ∈ a :=
    Finmap.mem_keys.mp (keys.symm ▸ List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨z,m,h⟩))
  have same (z) (m : z ∈ sta) (i) (h : i ∈ z.ids) : a.lookup i = v.heap.lookup i := by
    obtain ⟨_,row⟩ := Finmap.mem_iff.mp (mem z m i h)
    exact row.trans ((swapSplit pre).read (cut.read row)).symm
  have clean (z) (m : z ∈ sta) := ((held.rows.2.2 z m).mono pushed.contains).move (same z m)
  have stack : Refine.StackRows v.heap sta := by
    refine move_stack (retained_rows held) ?_
    intro z m
    obtain ⟨_,_,row⟩ := (held.rows.2.2 z m).header
    exact (pushed.contains _ _ row).trans row.symm
  refine ⟨move_stack stack ?_,clean⟩
  intro z m
  obtain ⟨_,_,row⟩ := (clean z m).header
  exact ((swapSplit after).read (cut.read row)).trans ((swapSplit pre).read (cut.read row)).symm

end Second

end DCH.Unified.Merger.TwoPhaseEngine
