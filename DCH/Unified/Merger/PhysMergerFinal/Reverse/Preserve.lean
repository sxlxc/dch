module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Engine
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion CertRefine ArchiveWindow
open DCH.Unified.JoinDelete Cleanup

open Second Refine
variable {base g frame h : Heap} {sta edit : List SiteData} {v t : State} {w : Word}

private theorem move_stack (rows : Refine.StackRows g sta)
    (keep : ∀ z ∈ sta, h.lookup z.addr = g.lookup z.addr) : Refine.StackRows h sta := by
  induction sta with
  | nil => trivial
  | cons z zs ih =>
    obtain ⟨⟨p,head⟩,tail⟩ := rows
    exact ⟨⟨p,(keep _ List.mem_cons_self).trans head⟩,ih tail (fun _ m => keep _ (.tail _ m))⟩

private theorem retained_rows (held : Kept base g w sta) : Refine.StackRows g sta := by
  induction held with
  | nil => trivial
  | @cons g prev xs z p tail _ fresh ih =>
    refine ⟨⟨p,by rw [Refine.stackHead,←tail.rows.2.1];exact Finmap.lookup_insert _⟩,move_stack ih ?_⟩
    intro y m
    obtain ⟨_,_,row⟩ := (tail.rows.2.2 y m).header
    exact Finmap.lookup_insert_of_ne _ (fun e => fresh (e ▸ Finmap.mem_of_lookup_eq_some row))

theorem save_feed {b : Bool} {ys : List SiteData} {o : Heap}
    (held : Kept base g (saved v (cell 31)) sta)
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

section
open SplitterFast
variable {S T : Finset Point} {L H : Finset Shortcut} {tab : CandidateTable T}
  {blocks : List (HeldSegment S L tab)} {b : Bool} {τ : Params} {base f : Heap} {x : Data}
  {ys zs : List SiteData} {start v : State} {regs : Fin R_win → Word} {w : Word}
  {raw : List (SiteBand S T H)} {j : Refine.Job T S L} {js : List (Refine.Job T S L)}
  {size : ℕ} {mode : BandJob → HeldSegment S L tab → Prop}
  {rel : SiteBand S T H → SiteData → Prop}

private theorem size_mono {g h : Heap} (inc : Seed.Contains g h) : g.keys.card ≤ h.keys.card := by
  apply Finset.card_le_card
  intro i m
  obtain ⟨_,rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp m)
  exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some (inc _ _ rd))

theorem stack_floor {pins : List ℕ} {h : Heap} {w : Word}
    (stack : Stack mode base rel h w raw zs blocks pins) :
    base.keys.card + zs.length ≤ h.keys.card := by
  induction stack with
  | nil => simp
  | ordinary _ _ _ fresh ih =>
    rw [DCH.Unified.JoinDelete.keys_insert_card_of_notMem _ fresh,List.length_cons]
    omega
  | skip _ rows ih | pair _ rows _ _ ih => exact ih.trans (size_mono rows.bounds.1)

theorem ids_length (zs : List SiteData) :
    (zs.flatMap SiteData.ids).length = (zs.flatMap payloadRows).length + zs.length := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,site_parts,payloadRows] at *
    omega

def extra (m : ℕ) := (6 + fastSplitter.C) * m + 6 + fastSplitter.C * m


def slack (size count : ℕ) :=
  10 + 4*size + 3*count + extra (slotBound size count)

theorem bounds {pins : List ℕ} {rest : Heap}
    (rep : Repaired raw) (p : rep.Packet size)
    (stack : Stack mode base rel start.heap w raw.reverse zs blocks.reverse pins)
    (reg : Region base f (zs.reverse.flatMap payloadRows ++ pins))
    (kept : Region rest f (zs.reverse.flatMap SiteData.ids))
    (models : blocks.Forall₂ (CandidateModels (!b) τ) ys) :
    peak rest (slotBound size blocks.length) ≤ start.size + slack size raw.length ∧
      capacity ys ≤ slack size raw.length := by
  have le := stack_floor stack
  have a := kept.cardinality
  rw [ids_length,List.length_reverse] at a
  have c := reg.cardinality
  rw [List.length_append] at c
  have small : rest.keys.card ≤ start.size := by unfold Store.size; omega
  have len := stack.length
  have haveSpace := (stack.shape.source_size rep p models).2
  have inc : slotBound size blocks.length ≤ slotBound size raw.length := by unfold slotBound;omega
  have later := Nat.mul_le_mul_left (6 + fastSplitter.C) inc
  have room := Nat.mul_le_mul_left fastSplitter.C inc
  unfold slack extra peak
  omega

end

end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse
