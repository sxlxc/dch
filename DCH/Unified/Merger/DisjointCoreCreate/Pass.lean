module
public import DCH.Unified.Merger.DisjointCoreCreate.Workspace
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

open MergerBands
open SymbolicCreate (HeapSub)

namespace Bands
variable {s t : Bank} {I : Inputs} {h g : Heap} {w : Word} {vs : List TaggedPoint}

def pass (p : MergerInit.Machine.Code) (i j : Port) (a b : Fin 16) (c d : Port) : Code :=
  .seq (pin 8) (call p i j) (storePair a b c d)

def Keeps (s t : Bank) (k : ℕ) := ∀ i : Port, i.val < k → slot t i = slot s i

theorem pass_runs {p : MergerInit.Machine.Code} {i j : Port} {a b : Fin 16}
    {c d : Port} {k n : ℕ} {Post : Heap → Word → Word → Prop}
    (lt : c.val < d.val) (room : s.size ≤ n)
    (run : ∀ x : Mem, x.heap = s.heap → x.reg 0 = slot s i → x.reg 1 = slot s j →
      ∃ y, Run p x y k n ∧ Post y.heap (y.reg a) (y.reg b)) :
    ∃ t, (pass p i j a b c d).Runs s t (k+8) n ∧
      Post t.heap (slot t c) (slot t d) ∧ Keeps s t c.val := by
  obtain ⟨u,go,out,save⟩ := call_runs (Post:=fun y => Post y.heap (y.reg a) (y.reg b)) room run
  obtain ⟨t,fin,eq,l,r,keep⟩ := storePair_runs u a b c d (fun e => lt.ne (congrArg Fin.val e))
  refine ⟨_,(Routine.seq_runs (pin 8) go fin).mono le_rfl (max_le le_rfl go.output_size),
    ?_,fun i h => (keep i (fun e => h.ne (congrArg Fin.val e)) (fun e => (h.trans lt).ne (congrArg Fin.val e))).trans (save i)⟩
  rw [eq,l,r];exact out

def src (b : Bool) : Port := if b then 3 else 2

theorem sourceAt (a : InputsAt I s) (b : Bool) :
    Renew.Cursor s.heap (slot s (src b)) (MergerInit.source I b) := by
  cases b
  · exact a false
  exact a true

theorem extend (a : Renew.Cursor h w vs) (sub : HeapSub h g) : Renew.Cursor g w vs := by
  obtain ⟨xs,sp,rows,e⟩ := a.points
  refine ⟨xs,sp.mono ?_,?_,e⟩
  · intro i m
    obtain ⟨r,l⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (sp.mem_keys _ m))
    exact (sub _ _ l).trans l.symm
  intro x m
  obtain ⟨r,l,fields⟩ := rows _ m
  exact ⟨r,sub _ _ l,fields⟩

theorem retain {k : ℕ} (a : InputsAt I s) (sub : HeapSub s.heap t.heap)
    (keep : Keeps s t k) (lo : 4 ≤ k) : InputsAt I t := by
  have same (b : Bool) : slot t (src b) = slot s (src b) :=
    keep _ (by cases b <;> exact lt_of_lt_of_le (by decide) lo)
  intro b
  have c := extend (sourceAt a b) sub
  rw [← same] at c
  cases b <;> exact c

def n (I : Inputs) (b : Bool) := (MergerInit.source I b).length

theorem lengths (I : Inputs) (b : Bool) :
    n I b + n I (!b) = I.left.length + I.right.length + 8 := by
  cases b <;> simp [n,MergerInit.source,west,east,wrap] <;> omega

end Bands

end DCH.Unified.Merger.DisjointCoreCreate
