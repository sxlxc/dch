module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseTraverse
import Mathlib.Tactic

/-! Install a new shortcut across adjacent historical runs. The price also counts every removed cut. -/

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


def replace (d : Bool) : Code := .seq 8 (cross d) (install d)

theorem replace_runs (path : Path root d r s.heap l g n)
    (a : Prepared g root d l r v z top)
    (lo : s.reg 0 = .ptr l.addr) (hi : s.reg 1 = .ptr r.addr) (tag : s.reg 2 = .ptr root) :
    ∃ t c, (replace d).Runs s t (43*n+74) (s.size+3) ∧
      Chord.Output g t.heap root d l r [v,z] top c ∧ t.reg 9 = .ptr c.addr ∧
      t.reg 0 = .ptr l.addr ∧ t.reg 1 = .ptr r.addr ∧ t.reg 2 = .ptr root := by
  obtain ⟨u,walk,eq,x,y,hdr⟩ := cross_runs path lo hi tag
  subst g
  obtain ⟨t,c,install,out,cut,left,right,hdr⟩ := install_runs a x y hdr
  have size := walk.output_size
  exact ⟨_,_,(Routine.seq_runs 8 walk install).mono (by omega) (by omega),
    out,cut,left,right,hdr⟩

theorem logical_runs (a : State x root h)
    (links : Links h root d (x.cuts d)) (mask : Compressed x h s.heap)
    (lane : x.lane d = pre ++ l::(vs ++ r::tail))
    (west : l.shortcut = none) (east : r.shortcut = none) (nonempty : vs ≠ [])
    (lo : s.reg 0 = .ptr l.addr) (hi : s.reg 1 = .ptr r.addr) (tag : s.reg 2 = .ptr root) :
    ∃ t c gone cs k m, (replace d).Runs s t
        (43 * ((visibleInside vs).length + gone.length) + 117) (s.size+3) ∧
      Model x h root d l r vs gone cs k c m ∧ Compressed (result x d cs c vs) m t.heap ∧
      t.reg 9 = .ptr c.addr ∧ t.reg 0 = .ptr l.addr ∧ t.reg 1 = .ptr r.addr ∧ t.reg 2 = .ptr root := by
  have clear : Boundary l ((vs++[r]).headD r) := fun i _ => by simp [west]
  obtain ⟨g,gone,keep,path,fr⟩ := traverse (Frame.init a links mask) lane east clear
    (List.nil_subset _) le_rfl
  rw [List.nil_append,List.nil_append] at fr
  have first := List.head?_eq_some_head nonempty
  have last := List.getLast?_eq_some_getLast nonempty
  obtain ⟨_,_,run,out,cut,left,right,hdr⟩ :=
    replace_runs path (fr.prepared lane first last) lo hi tag
  obtain ⟨_,_,model,compressed⟩ := from_frame fr out lane west east first last
  exact ⟨_,_,gone,_,_,_,run.mono (by omega) le_rfl,model,compressed,cut,left,right,hdr⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.AdjacentRun
