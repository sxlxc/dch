module
public import DCH.Unified.Merger.SpineCore.CrossTarget
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Cross
open Overlay Historical Seeding Axis DisjointCoreFront
open Set
variable {S T : Finset Point} {G K : Finset Shortcut} {τ : Params} {A I : Inputs}
  {x : Data} {g base h f : Heap} {r : ℕ} {tab : IncidentTable}
  {d : Bool} {c : Columns} {z : SiteData} {o : OwnerRec}

theorem side_eq {p q : Point} {b : Bool} (m : Model τ A I x c)
    (a : p ∈ upperVertices (Stu A d)) (u : q ∈ upperVertices (Stu A b)) (eq : p = q) : d = b := by
  subst q
  have l := upperVertices_subset _ a
  have h := upperVertices_subset _ u
  cases d <;> cases b
  · rfl
  · exact (Finset.disjoint_left.mp m.pad.apart l h).elim
  · exact (Finset.disjoint_left.mp m.pad.apart h l).elim
  rfl

variable {w : Joint A d}

theorem left_match (live : LiveGraph x r base g tab) (m : Model τ A I x c)
    (mz : z ∈ spine x) (mo : o ∈ owners x) (desc : Describes τ o d w) :
    sourceOf true z = some o.leftSrc ↔ c.hi z = w.e.point.1 := by
  constructor
  · intro hit
    have kind : z.hi.kind = .equality := by
      by_contra n
      simp [sourceOf,Pin.edge,n] at hit
    obtain ⟨v,l,ml,col,a⟩ := m.high (d:=!z.polarity) mz (by simp) kind
    have val : l.a = o.leftSrc := by simpa [sourceOf,Pin.edge,kind,ml,fromLine] using hit
    have eq := a.symm.trans ((congrArg (Loc.eval τ) val).trans desc.left)
    have side := side_eq m v.e.edge.1 w.e.edge.1 eq
    subst d
    exact col.trans (Turn.left_iff.mp eq)
  intro eq
  have pol := m.before (w:=w) mz eq
  have kind : z.hi.kind = .equality := by
    have e : c.hi z = w.i.point.1 := eq.trans (congrArg Prod.fst w.same.symm)
    cases d <;> exact m.equal (high:=true) mz pol w.i e
  obtain ⟨v,l,ml,col,a⟩ := m.high mz pol kind
  have hit : sourceOf true z = some l.a := by simp [sourceOf,Pin.edge,kind,ml,fromLine]
  obtain ⟨s,ms,own⟩ := List.mem_filterMap.mp mo
  have sub : o.leftSrc ∈ x.all := (owner_access live.graph ms own).2.2 false
  rw [hit]
  exact congrArg some (Compare.eval_inj m.cert m.pad (source_mem live mz hit) sub
    (a.trans ((Turn.left_iff.mpr (col.symm.trans eq)).trans desc.left.symm)))

theorem right_match (live : LiveGraph x r base g tab) (m : Model τ A I x c)
    (mz : z ∈ spine x) (mo : o ∈ owners x) (desc : Describes τ o d w) :
    sourceOf false z = some o.rightSrc ↔ c.lo z = w.e.point.1 := by
  constructor
  · intro hit
    have kind : z.lo.kind = .equality := by
      by_contra n
      simp [sourceOf,Pin.edge,n] at hit
    obtain ⟨v,l,ml,col,b⟩ := m.low mz rfl kind
    have val : l.b = o.rightSrc := by simpa [sourceOf,Pin.edge,kind,ml,fromLine] using hit
    have eq := b.symm.trans ((congrArg (Loc.eval τ) val).trans desc.right)
    have side : z.polarity = d := by simpa using side_eq m v.i.edge.2.1 w.i.edge.2.1 eq
    subst d
    exact col.trans (Turn.right_iff.mp eq)
  intro eq
  have pol := m.after (w:=w) mz eq
  have kind : z.lo.kind = .equality := m.equal (high:=false) mz pol w.e eq
  obtain ⟨v,l,ml,col,b⟩ := m.low mz pol kind
  have hit : sourceOf false z = some l.b := by simp [sourceOf,Pin.edge,kind,ml,fromLine]
  obtain ⟨s,ms,own⟩ := List.mem_filterMap.mp mo
  have sub : o.rightSrc ∈ x.all := (owner_access live.graph ms own).2.2 true
  rw [hit]
  exact congrArg some (Compare.eval_inj m.cert m.pad (source_mem live mz hit) sub
    (b.trans ((Turn.right_iff.mpr (col.symm.trans eq)).trans desc.right.symm)))

end Cross

end DCH.Unified.Merger.SpineCore.Init
