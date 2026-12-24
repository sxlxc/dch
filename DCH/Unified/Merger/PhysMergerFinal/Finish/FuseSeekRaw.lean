module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseEntry
public import DCH.Unified.Merger.PhysMergerFinal.Fixed.Touch
import Mathlib.Tactic

/-! The first vertex beyond an ordinary marker is an endpoint of its support edge. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Seek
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



open SpineCore.Init Overlay Start.Fixed
variable {J A : Inputs} {G : Finset Point} {name : TieBookWrapper.Name}
  {e : BoundRec} {job : Job} {east high : Bool} {pt : Point}
  {m : ℝ} {ll rr : Option Loc} {ray : Line}

/-- At any backing edge supporting the observed point, its column lies
strictly between the edge endpoints. -/
theorem inside_edge {p q : Point} (adj : Adjacent (upperVertices T) p q)
    (hit : pt.2 = edgeHeight p q pt.1) (live : pt ∈ upperClosure T) (miss : pt ∉ T) :
    pt.1 ∈ Set.Ioo p.1 q.1 := by
  let k : Shortcut := ⟨p,q,adj.2.2.1⟩
  have touch := show k.height pt.1 = pt.2 from hit.symm
  have left : k.height p.1 = p.2 := by simp [k,Shortcut.height]
  have right : k.height q.1 = q.2 := by
    simp [k,Shortcut.height,edgeSlope,div_mul_cancel₀ _ (sub_pos.mpr adj.2.2.1).ne']
  have no {v : Point} (mv : v ∈ upperVertices T) (same : k.height v.1 = v.2) :
      pt.1 ≠ v.1 := by
    intro col
    have eq : pt = v := Prod.ext col (by rw [←touch,col,same])
    exact miss (eq.symm ▸ upperVertices_subset _ mv)
  constructor
  · by_contra! bad
    exact left.not_lt (SpliceView.above_intermediate k (bad.lt_of_ne (no adj.1 left))
      adj.2.2.1 live adj.2.1.1 adj.1 touch.le right.le)
  by_contra! bad
  exact right.not_lt (SpliceView.above_intermediate k adj.2.2.1
    (bad.lt_of_ne (no adj.2.1 right).symm) adj.1.1 live adj.2.1 left.le touch.le)

theorem raw_answer (east : Bool)
    (live : ∀ v ∈ vs, v.eval τ ∈ upperVertices T)
    (ml : l ∈ vs) (mr : r ∈ vs)
    (adj : Adjacent (upperVertices T) (l.eval τ) (r.eval τ))
    (col : m ∈ Set.Ioo (l.eval τ).1 (r.eval τ).1)
    (clear : ∀ w ∈ H, m ∉ w.extent (upperClosure T)) :
    Answer east τ T H m vs (some (if east then r else l)) := by
  constructor
  · rintro u hu
    obtain rfl := Option.some.inj (show some (if east then r else l) = some u from hu)
    split <;> assumption
  intro v mv
  have away : ∀ w ∈ H, m ∈ w.extent (upperClosure T) →
      (v.eval τ).1 ∉ w.extent (upperClosure T) := fun w mw hit => (clear w mw hit).elim
  rw [thru,and_iff_left away]
  cases east
  · simp only [column,Bool.false_eq_true,ite_false,neg_lt_neg_iff,
      Option.mem_def,Option.some.injEq,exists_eq_left',neg_le_neg_iff]
    refine ⟨fun lt => le_of_not_gt fun gt => ?_,fun le => le.trans_lt col.1⟩
    exact (lt.trans col.2).not_ge (adj.2.2.2 _ (live _ mv) gt)
  simp only [column,ite_true,Option.mem_def,Option.some.injEq,exists_eq_left']
  exact ⟨fun lt => adj.2.2.2 _ (live _ mv) (col.1.trans lt),fun le => col.2.trans_le le⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Seek
