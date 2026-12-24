module

public import DCH.Merger.TieChain
import Mathlib.Tactic

/-! An input with outer guards has exactly one coded vertex per public vertex. Shared coordinates choose the left occurrence until its priority is lowered. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Tie
open Filter Perturb
open scoped Topology Classical


variable {U B E : Finset Mark} {a b c l r : Mark} {u v : ℝ}
  {p q : Point} {R : Finset Point}

variable {H K : Finset Point} {I J : Inputs} {d : Bool} {L : List Point}
  {C : Coding R}

theorem leader_mem (H : Finset Point) (m : p∈I.points) : p∈I.side (leader I H p) := by
  simp only [leader,Inputs.side,decide_eq_true_eq]
  simp only [Inputs.points,Finset.mem_union,List.mem_toFinset] at m
  split <;> tauto

theorem key_mem (H : Finset Point) (m : p∈I.points) : key I H p∈marks I H :=
  on_marks _ _ _ (on_mem H (leader_mem H m))

theorem choose_best (H : Finset Point) (m : p∈I.side d) :
    (mark H d p).score≤(key I H p).score := by
  cases d <;> by_cases left : p∈I.left <;> by_cases right : p∈I.right <;> by_cases low : p∈H <;>
    norm_num [Inputs.side,left,right,low,key,leader,mark,Mark.score,Level.score] at *

theorem selects (I : Inputs) (H : Finset Point) : Selects (marks I H) (key I H) := by
  intro p m
  rw [points] at m
  refine ⟨rfl,key_mem H m,?_⟩
  intro b mb eq
  change b.pt=p at eq
  subst p
  have best := choose_best H (mem_marks.mp mb).1
  exact (congrArg Mark.score (mem_marks.mp mb).2).le.trans best

theorem separate (H : Finset Point) (legal : I.Legal) : Separate (marks I H) := by
  intro a ma b mb eq same
  obtain ⟨l,r⟩ := mem_marks.mp ma
  obtain ⟨f,g⟩ := mem_marks.mp mb
  rw [same] at f g
  rw [legal.side_canonical a.side] at l f
  have pt : b.pt=a.pt := upperVertex_x_injective (mem_upperChain.mp f) (mem_upperChain.mp l) eq
  exact g.trans ((congrArg _ pt).trans r.symm)

def Guarded (I : Inputs) : Prop :=
  ∀p∈I.left,∀q∈I.right,q.1=p.1 → (∃l∈I.points,l.1<p.1) ∧ ∃r∈I.points,p.1<r.1

theorem Guarded.bracket (ok : Guarded I) (H : Finset Point) : Bracketed (marks I H) := by
  intro a ma b mb x diff
  have one := (mem_marks.mp ma).1
  have two := (mem_marks.mp mb).1
  have bound : (∃l∈I.points,l.1<a.x) ∧ ∃r∈I.points,a.x<r.1 := by
    cases ha : a.side <;> cases hb : b.side <;> rw [ha,hb] at diff <;> try contradiction
    · rw [ha] at one;rw [hb] at two
      exact ok _ one _ two x
    · rw [ha] at one;rw [hb] at two
      rw [←x]
      exact ok _ two _ one x.symm
  obtain ⟨⟨l,ml,lt⟩,r,mr,rt⟩ := bound
  exact ⟨⟨_,key_mem H ml,lt⟩,_,key_mem H mr,rt⟩

theorem Coding.visible (C : Coding R) (sub : I.points⊆R) (ok : Guarded I) (H : Finset Point) :
    (C.paint H I).visible=I.visible.map (C.top I H) := by
  rw [Inputs.visible,C.all,C.chain (within H sub) (ok.bracket H) (selects I H),points]
  rfl

theorem Coding.gp (C : Coding R) (sub : I.points⊆R) (legal : I.Legal) (H : Finset Point) :
    GeneralPosition (C.paint H I).points := by
  rw [C.all]
  exact C.general _ (within H sub) (separate H legal)

theorem Coding.disjoint (C : Coding R) (sub : I.points⊆R) (H : Finset Point) :
    Disjoint (C.paint H I).left.toFinset (C.paint H I).right.toFinset := by
  refine Finset.disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨p,m,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  obtain ⟨q,n,same⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
  have eq := C.injective (show mark H true q∈pool R from mem_pool.mpr (sub (side_in (d:=true) n)))
    (show mark H false p∈pool R from mem_pool.mpr (sub (side_in (d:=false) m))) same
  have impossible := congrArg Mark.side eq
  simp only [mark_side,Bool.true_eq_false] at impossible

end DCH.Merger.Tie
