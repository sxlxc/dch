module
public import DCH.Unified.Merger.DisjointCoreCreate.Save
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

namespace Bands
variable {s y v : Bank} {i : ℕ}

theorem restore_runs (a : Saved s y i) (zero : slot s 4 = .nil) (hp : v.heap = y.heap)
    (saved : Keeps y v 9) :
    ∃ t, (inCore (load.toRoutine 8)).Runs v t 17 v.size ∧ t.heap = s.heap ∧
      small t = small s := by
  let m := small v
  let p := small s
  have ptr : m.reg 4 = .ptr i := (saved 4 (by decide)).trans a.ptr
  have eq : m.heap = p.heap.insert i (bundle p) := hp.trans a.heap
  have erase : (p.heap.insert i (bundle p)).erase i = p.heap := by
    apply Finmap.ext_lookup;intro j
    by_cases e : j = i
    · subst j;rw [Finmap.lookup_erase];exact (Finmap.lookup_eq_none.mpr a.fresh).symm
    rw [Finmap.lookup_erase_ne e,Finmap.lookup_insert_of_ne _ e]
  let u := (((((((m.put 9 (p.reg 9)).put 10 (p.reg 10)).put 11 (p.reg 11)).put 12
    (p.reg 12)).put 13 (p.reg 13)).put 14 (p.reg 14)).put 15 (p.reg 15)).put 4 .nil
  let z : Mem := ⟨u.reg,p.heap⟩
  have ev : load.exec m = some z := by
    simp +decide [load,Step.seqList,Step.exec,Store.put,ptr,eq,z,u,erase]
    rfl
  have same : z = p := by
    refine (Store.mk.injEq ..).mpr ⟨?_,rfl⟩
    have low (j : Port) (h : j.val < 9) (ne : j ≠ 4) :=
      (saved j h).trans (a.keep j h ne)
    funext j
    fin_cases j <;> simp +decide [u,Store.put] <;> try rfl
    · exact low 0 (by decide) (by decide)
    · exact low 1 (by decide) (by decide)
    · exact low 2 (by decide) (by decide)
    · exact low 3 (by decide) (by decide)
    · exact zero.symm
    · exact low 5 (by decide) (by decide)
    · exact low 6 (by decide) (by decide)
    · exact low 7 (by decide) (by decide)
    exact low 8 (by decide) (by decide)
  obtain ⟨t,go,e⟩ := inCore_runs (s:=v) (Step.sound _ 8 ev).1
  exact ⟨_,go,congrArg (fun w : Mem => w.heap) e,e.trans same⟩

theorem recovery {I : Inputs} {b : Bool} {f : Heap} (g : Generated I b f s)
    (hp : v.heap = s.heap) (eq : small v = small s) : Generated I b f v := by
  have h (j : Port) (lt : j.val < 16) : slot v j = slot s j :=
    congrArg (fun p : Mem => p.reg ⟨j.val,lt⟩) eq
  obtain ⟨p,r,m,c⟩ := g
  constructor
  · simp only [tempHeads,MergerInit.heads,temps,List.map_cons,List.map_nil] at p ⊢
    rw [hp,h 15 (by decide),h 13 (by decide),h 14 (by decide),h 11 (by decide),
      h 12 (by decide),h 9 (by decide),h 10 (by decide)]
    exact p
  · rw [hp,h 13 (by decide)];exact r
  · rw [hp,h 11 (by decide)];exact m
  rw [hp,h 15 (by decide)];exact c

end Bands
end DCH.Unified.Merger.DisjointCoreCreate
