module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Index.Overlay
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Index
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion
open DCH.Unified.JoinDelete Cleanup

open Refine MergerCharges
open FingerTree24Mut (Step)

open SymbolicApply

variable {f g u o : Heap} {i a n : ℕ} {r : Row}
    {prev l b : Word} {s t : State}

def backup (i : ℕ) (r : Row) (prev : Word) : Row :=
  ![.ptr i,r 4,r 5,prev,.nil,.nil,.nil,.nil,.nil,.nil]

def install (h : Heap) (i a : ℕ) (r : Row) (l b prev : Word) :=
  (h.insert i (mark r l b)).insert a (backup i r prev)

/-- The journal saves old words exactly, including when a pivot already had a
cached pair. Every fresh cell is released by the inverse traversal. -/
inductive Log (f : Heap) : Heap → Word → ℕ → Prop
  | nil : Log f f .nil 0
  | push {h prev n i a r l b} : Log f h prev n → h.lookup i = some r → a ∉ h →
      Log f (install h i a r l b prev) (.ptr a) (n+1)

theorem Log.size (log : Log f g prev n) : g.keys.card = f.keys.card+n := by
  induction log with
  | nil => rfl
  | @push h prev n i a r l b _ rd fresh ih =>
    have ne : a ≠ i := fun e => fresh (e.symm ▸ Finmap.mem_of_lookup_eq_some rd)
    have m := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)
    rw [install,keys_insert_card_of_notMem _ (by simp [Finmap.mem_keys,ne,fresh]),
      keys_insert_card_of_mem _ m,ih,Nat.add_assoc]

private theorem reinsert (rd : f.lookup i = some r) : f.insert i r = f := by
  apply Finmap.ext_lookup
  intro k
  by_cases e : k = i
  · subst k;rw [Finmap.lookup_insert,rd]
  rw [Finmap.lookup_insert_of_ne _ e]

private theorem reset (r : Row) (l b : Word) : mark (mark r l b) (r 4) (r 5) = r := by
  funext k
  fin_cases k <;> simp +decide [mark]

def pop : Step R_tp 10 := .seqList [
  .copy (slot (cell 30)) (port 4),
  .read (port 4) 0 (port 1), .read (port 4) 1 (port 2),
  .read (port 4) 2 (port 3), .read (port 4) 3 (slot (cell 30)),
  .free (port 4), .write (port 1) 4 (port 2), .write (port 1) 5 (port 3)]

def restore : Machine := repeatWhileNeq (slot (cell 30)) (slot (arg 9)) (port 27)
  (pop.toRoutine (port 27))

def Preserves (s t : State) := t.reg (port 0) = s.reg (port 0) ∧
  ∀ j, j ≠ cell 30 → saved t j = saved s j

theorem Preserves.trans {v : State} (p : Preserves s t) (q : Preserves t v) :
    Preserves s v := ⟨q.1.trans p.1,fun j d => (q.2 j d).trans (p.2 j d)⟩

theorem pop_runs (old : g.lookup i = some r) (free : a ∉ g)
    (part : Split s.heap (install g i a r l b prev) o) (hd : saved s (cell 30) = .ptr a) :
    ∃ t, (pop.toRoutine (port 27)).Runs s t 15 s.size ∧ Split t.heap g o ∧
      saved t (cell 30) = prev ∧ Preserves s t := by
  have m : i ∈ g := Finmap.mem_of_lookup_eq_some old
  have ne : a ≠ i := by rintro rfl;exact free m
  have fresh : a ∉ g.insert i (mark r l b) := by simp [ne,free]
  have rd : s.heap.lookup a = some (backup i r prev) := part.read (Finmap.lookup_insert _)
  have ma := Finmap.mem_of_lookup_eq_some rd
  have sp : Split (s.heap.erase a) (g.insert i (mark r l b)) o := by
    have h := part.erase (i:=a) (by simp [install])
    rwa [install,rows_erase_insert_of_notMem fresh] at h
  have cut : (s.heap.erase a).lookup i = some (mark r l b) := sp.read (Finmap.lookup_insert _)
  let reg := (((((s.put (port 4) (.ptr a)).put (port 1) (.ptr i)).put
    (port 2) (r 4)).put (port 3) (r 5)).put (slot (cell 30)) prev).reg
  let t : State := ⟨reg,(s.heap.erase a).insert i r⟩
  have run : pop.exec s = some t := by
    have p : s.reg (slot (cell 30)) = .ptr a := hd
    have eq : Function.update (Function.update (mark r l b) 4 (r 4)) 5 (r 5) = r :=
      reset r l b
    have v0 : backup i r prev 0 = .ptr i := rfl
    have v1 : backup i r prev 1 = r 4 := rfl
    have v2 : backup i r prev 2 = r 5 := rfl
    have v3 : backup i r prev 3 = prev := rfl
    simp +decide [pop,Step.exec,Step.seqList,Store.put,t,reg,p,rd,v0,v1,v2,v3,ma,cut,eq]
  refine ⟨t,(Step.sound _ _ run).1,?_,?_,?_,?_⟩
  · have h := sp.insert (i:=i) (sp.sep _ (Finmap.mem_insert.mpr (.inl rfl))) r
    rw [Finmap.insert_insert,reinsert old] at h
    exact h
  · simp [reg_saved,t,reg,Store.put]
  · simp +decide [t,reg,Store.put]
  intro j d
  simp only [reg_saved,t,reg,Store.put,Function.update_of_ne (slots_ne (Fin.val_ne_of_ne d)),
    Function.update_of_ne (apart _ _)]

theorem Log.restore_runs (log : Log f g prev n) (part : Split s.heap o g)
    (hd : saved s (cell 30) = prev) (zero : saved s (arg 9) = .nil) :
    ∃ t, restore.Runs s t (17*n+1) s.size ∧ Split t.heap o f ∧ Preserves s t := by
  induction log generalizing s with
  | nil =>
    exact ⟨s,whileNeq_done (hd.trans zero.symm),part,rfl,fun _ _ => rfl⟩
  | @push h prev n i a r l b _ rd fresh ih =>
    obtain ⟨v,one,split,next,keep⟩ := pop_runs rd fresh (swapSplit part) hd
    obtain ⟨t,two,out,rest⟩ := ih (swapSplit split) next ((keep.2 _ (by decide)).trans zero)
    have ne : s.reg (slot (cell 30)) ≠ s.reg (slot (arg 9)) := by
      rw [←reg_saved,←reg_saved,hd,zero];simp
    refine ⟨t,(whileNeq_step ne one two).mono ?_ ?_,out,keep.trans rest⟩
    · omega
    have := one.output_size
    omega

end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Index
