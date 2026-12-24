module

public import DCH.Merger.InitialBraces
public import DCH.Merger.BridgeCrossing
import Mathlib.Tactic

/-! The outer chain contains both extreme points of the inner chain
strictly below its roof. This rules out every vertical equality, including
a contact at either extreme column. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical GuardIndex Seeding Exchange
open scoped Classical

namespace Rim
variable {S T : Finset Point} {l r p q x y : Point} {t : ℝ}

structure Nested (S T : Finset Point) (l r : Point) : Prop where
  left : l∈upperVertices T
  right : r∈upperVertices T
  lower : ∀z∈T,l.1≤z.1
  upper : ∀z∈T,z.1≤r.1
  low : l∈interior (upperClosure S)
  high : r∈interior (upperClosure S)

theorem below (bounded : p∈upperVertices T) (within : p∈interior (upperClosure S))
    (a : q∈upperHull S) (b : q∈upperHull T) : q.1≠p.1 := by
  intro eq
  have cl : q∈upperClosure T := (isClosed_upperClosure T).closure_eq ▸ b.1
  have h : (p.1,q.2)∈upperClosure T := by rw [←eq]; exact cl
  apply a.2
  obtain ⟨domain,lt⟩ := interior_iff_roof.mp within
  apply interior_iff_roof.mpr
  rw [eq]
  exact ⟨domain,(upperVertex_top bounded h).trans_lt lt⟩

theorem Nested.common (h : Nested S T l r) (a : q∈upperHull S) (b : q∈upperHull T) :
    InnerSpan (UpperChain S) q.1 ∧ InnerSpan (UpperChain T) q.1 := by
  have cl : q∈upperClosure T := (isClosed_upperClosure T).closure_eq ▸ b.1
  obtain ⟨⟨u,mu,lu⟩,v,mv,rv⟩ := (closure_iff_roof.mp cl).1
  have left := ((h.lower u (upperVertices_subset _ (mem_upperChain.mp mu))).trans lu).lt_of_ne
    (below h.left h.low a b).symm
  have right := (rv.trans (h.upper v (upperVertices_subset _ (mem_upperChain.mp mv)))).lt_of_ne
    (below h.right h.high a b)
  obtain ⟨c,hc,cx⟩ := (interior_iff_roof.mp h.low).1.1
  obtain ⟨d,hd,dx⟩ := (interior_iff_roof.mp h.high).1.2
  exact ⟨⟨⟨c,hc,cx.trans left⟩,d,hd,right.trans dx⟩,
    ⟨l,mem_upperChain.mpr h.left,left⟩,r,mem_upperChain.mpr h.right,right⟩

theorem at_roof (a : q∈upperHull S) (inner : InnerSpan (UpperChain S) q.1) :
    q.2=roof (UpperChain S) q.1 := by
  have cl : q∈upperClosure S := (isClosed_upperClosure S).closure_eq ▸ a.1
  exact (closure_iff_roof.mp cl).2.antisymm
    (le_of_not_gt (fun lt => a.2 (interior_iff_roof.mpr ⟨inner,lt⟩)))

end Rim

end DCH.Merger
