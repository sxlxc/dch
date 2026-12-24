module

public import DCH.Unified.Merger.SiteWorklist.Harvest
public import DCH.Unified.Merger.SiteWorklist.Ownership
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

namespace Harvest
open Fusion

variable {s : State} {base g f h : Rows 10} {x : Site} {xs ys : List Site}
    {bs : List Span} {i : ℕ}

def start : Micro := .seqList [.copy 34 35,.clear 34,.clear 33,.clear 32]
def routine : Code := .seq 33 (start.toRoutine 33) loop
def fused (f : Rows 10) (xs : List Site) := combine (spans f xs.reverse) []
def price (n : ℕ) := (fee+2)*n+9

theorem routine_runs (rep : WorklistRep base (s.reg 34) xs.reverse s.heap)
    (ok : ∀ x ∈ xs, Usable base x) :
    ∃ t front g, routine.Runs s t (price xs.length) (s.size+xs.length) ∧
      List.Forall₂ Rel (solids xs) front ∧
      WorklistRep base (t.reg 32) front g ∧ Link g (t.reg 34) (fused base xs) t.heap := by
  let u := (((s.put 35 (s.reg 34)).put 34 .nil).put 33 .nil).put 32 .nil
  have ini : (start.toRoutine 33).Runs s u 7 s.size := (Step.sound _ _ rfl).1
  have q : Queue base u xs.reverse [] [] := ⟨rfl,base,base,.nil,.nil,rep⟩
  obtain ⟨t,front,run,rel,_,g,f,out,l,pending⟩ := loop_runs q
    (fun x hx => ok _ (List.mem_reverse.mp hx))
  generalize t.reg 35 = w at pending
  generalize h : t.heap = r at pending
  cases pending
  rw [List.append_nil] at out
  rw [List.reverse_reverse] at rel
  rw [List.length_reverse,show u.size = s.size from rfl] at run
  exact ⟨t,front,g,(Routine.seq_runs 33 ini run).mono (by unfold price;omega) (by omega),
    rel,out,h.symm ▸ l⟩

theorem count {p} (r : WorklistRep base p xs h) :
    base.keys.card+xs.length ≤ h.keys.card := by
  induction r with
  | nil => simp
  | cons _ _ d n ih =>
    rw [FingerTree24Mut.keys_insert_card_of_notMem _ (fun m => n (Finmap.mem_keys.mp m)),
      rows_union_card d,List.length_cons]
    omega

open Active
theorem carry {S T : Finset Point} {H : Finset Shortcut} {read : Decoder S T H}
    {v : Word} {packets : List Site} {bill}
    (trace : History read g xs h ys bill) (trees : WorklistRep base v packets g) :
    ∃ k, Seed.Contains base k ∧ WorklistRep k v packets h := by
  induction trace generalizing base with
  | done => exact ⟨base,fun _ _ lk => lk,trees⟩
  | step mv _ _ charge more ih =>
    cases mv <;> try exact ih trees
    case hit b u is zs ds q cost ctx data eq tr live n _ =>
      obtain ⟨k,inc,p⟩ := ih (trees.addRow n (Inversion.contact u))
      refine ⟨k,?_,p⟩
      intro j r lk
      have ne : j ≠ Inversion.freshId u := fun e => n (trees.sub (e ▸ Finmap.mem_of_lookup_eq_some lk))
      exact inc _ _ (by rw [Finmap.lookup_insert_of_ne _ ne,lk])

theorem conserved (a : List.Forall₂ Rel xs ys) : reserve xs = reserve ys := by
  induction a with
  | nil => rfl
  | cons h _ ih =>
    obtain ⟨w,rfl⟩ := h
    simp only [reserve,List.map_cons,List.sum_cons,archived] at ih ⊢
    rw [ih]

end Harvest

end DCH.Unified.Merger.SiteWorklist
