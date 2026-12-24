module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseWash
import Mathlib.Tactic

/-! Clear obsolete incoming pins and refresh a whole historical run. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.AdjacentRun
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}



variable {dst : Data}

theorem Processed.pays (pr : Processed x h root d vs dst g t gone) :
    score vs ≤ (visibleInside vs).length + gone.length := by
  unfold score
  apply Nat.add_le_add_left
  rcases pr.trace with ⟨rfl,_⟩ | ⟨_,_,_,cut,_⟩
  · simp [owners]
  obtain ⟨_,fr,_⟩ := cut.trace
  have inc : owners vs ⊆ (gone.map Cut.addr).toFinset := by
    intro i m
    obtain ⟨v,mv,e⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp m)
    exact List.mem_toFinset.mpr (fr.covered v mv i e)
  exact (Finset.card_le_card inc).trans (by simpa using (gone.map Cut.addr).toFinset_card_le)

def washProgram (d : Bool) : Code := .seq 8 wash (program d)
def washCharge (vs : List Loc) (gone : List Cut) :=
  63 * ((visibleInside vs).length + gone.length) + 111

theorem washProgram_runs (a : State x root h)
    (links : ∀ b, Links h root b (x.cuts b)) (mask : Compressed x h s.heap) (ok : Allowed x h)
    (lane : x.lane d = pre ++ vs ++ tail)
    (west : Separate vs pre) (east : Separate vs tail)
    (lo : s.reg 0 = front (vs.map Loc.addr))
    (hi : s.reg 1 = optPtr (vs.map Loc.addr).getLast?) (tag : s.reg 2 = .ptr root) :
    ∃ t dst g gone,
      (washProgram d).Runs s t (washCharge vs gone) (s.size+3) ∧
      Processed x (rinse h vs) root d vs dst g t gone ∧
      t.reg 0 = s.reg 0 ∧ t.reg 1 = s.reg 1 ∧ t.reg 2 = s.reg 2 := by
  obtain ⟨u,first,hp,p,q,r⟩ := wash_runs a links mask ok lane west east lo hi tag
  have inc : vs ⊆ x.lane d := by intro v m;simp [lane,m]
  obtain ⟨a',ls,comp⟩ := wash_state a links mask inc
  rw [←hp] at comp
  obtain ⟨t,dst,g,gone,go,out,left,right,key⟩ := program_runs a' ls comp lane west east
    (p.trans lo) (q.trans hi) (r.trans tag)
  have paid := out.pays
  have size := first.output_size
  refine ⟨t,dst,g,gone,(Routine.seq_runs 8 first go).mono ?_ (by omega),out,
    left.trans p,right.trans q,key.trans r⟩
  unfold washCharge charge
  omega

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.AdjacentRun
