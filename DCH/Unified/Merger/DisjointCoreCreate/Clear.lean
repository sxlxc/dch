module
public import DCH.Unified.Merger.DisjointCoreCreate.CutStage
public import DCH.Unified.Merger.MergerInit.Clear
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

open MergerInit (Piles)
namespace Bands
def rows : MergerInit.Slots 19 := (15,2)::temps
def release : Code := (MergerInit.Cleanup.clear rows).bank spare

variable {s : Bank} {I : Inputs} {b : Bool} {f : Heap}

theorem release_runs (p : Piles f s.heap ((slot s 15,2)::tempHeads s)) :
    ∃ t k, release.Runs s t k s.size ∧ t.heap = f ∧ (∀ i, slot t i = slot s i) ∧
      k+7*f.keys.card ≤ 7*s.size+42 := by
  obtain ⟨u,k,run,hp,keep,cost⟩ := MergerInit.Cleanup.clear_runs rows (s:=wide s) p
  have go := (MergerInit.Cleanup.clear rows).bank_runs (s.extra (R:=35) (K:=spare)) run
  rw [show (wide s).extend (s.extra (R:=35) (K:=spare)) = s from Store.extend_base s] at go
  refine ⟨_,_,go,hp,?_,cost⟩
  intro i
  change (wide (u.extend (s.extra (R:=35) (K:=spare)))).reg (Fin.castAdd 16 i) = _
  unfold wide;rw [Store.base_extend];exact congrFun keep i

theorem Generated.release_runs (a : Generated I b f s) :
    ∃ t k, release.Runs s t k s.size ∧ t.heap = f ∧ (∀ i, slot t i = slot s i) ∧
      k+7*f.keys.card ≤ 7*s.size+42 := Bands.release_runs a.piles

theorem Generated.sub (a : Generated I b f s) : SymbolicCreate.HeapSub f s.heap :=
  a.piles.inc

/-- Release the staging lists in the presence of newly installed permanent records. -/
theorem release_framed {g a h : Heap} (tmp : Piles f h ((slot s 15,2)::tempHeads s))
    (split : TieBookWrapper.Split s.heap a h)
    (eq : g = a ∪ f) :
    ∃ t k, release.Runs s t k s.size ∧ t.heap = g ∧ (∀ i, slot t i = slot s i) ∧
      k+7*g.keys.card ≤ 7*s.size+42 := by
  obtain ⟨z,rfl,sep,p⟩ := tmp.split
  obtain ⟨az,_⟩ := rows_disjoint_union_right.mp split.sep
  have part : s.heap = z ∪ g := by
    rw [split.eq,eq,← Finmap.union_assoc,rows_union_comm az,Finmap.union_assoc]
  apply release_runs
  rw [part]
  exact p.frame (by rw [eq];exact rows_disjoint_union_right.mpr ⟨rows_disjoint_comm az,sep⟩)

end Bands

end DCH.Unified.Merger.DisjointCoreCreate
