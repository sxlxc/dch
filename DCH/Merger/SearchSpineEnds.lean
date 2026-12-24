module

public import DCH.Merger.SearchSpineAdjacent
import Mathlib.Tactic

/-! Identify the first and last incident records of a nonempty
opposite streak without traversing its interior. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

variable {S T V : Finset Point} {H K : Finset Shortcut}
  {tab : CandidateTable T} {table : CandidateTable S} {source : CandidateTable V}
  {p q r : SiteEnd T S K} {u w : SiteEnd S T H} {ss : Sites table u w}
  {rev : Opposite (K:=K) tab ss.bands}

open ReverseWing Links
variable {α β : EdgeEquality T S K} {e f : EdgeEquality S T H} {g : Store}
  {i j : SiteEnd S T H}

def Piece (xs : Tape) (p q : SiteEnd T S K) :=
  ∃x∈xs,x.1=p.point ∧ x.2.1=q.point ∧ x.2.2.2.1=signal p ∧ x.2.2.2.2=signal q

theorem Piece.lift (piece : Piece xs p q) (sub : xs⊆ys) : Piece ys p q := by
  obtain ⟨x,m,fields⟩ := piece
  exact ⟨x,sub m,fields⟩

theorem first_piece (s : HeldSites tab p q) (wide : p.point.1<q.point.1) :
    ∃i,Piece ((tokens s).map ready) p i ∧
      (i=q ∨ i.point.1∈Ioo p.point.1 q.point.1) := by
  cases s with
  | done => exact wide.false.elim
  | @step a b c cell tail =>
    refine ⟨b,⟨_,List.mem_cons_self,rfl,rfl,rfl,rfl⟩,?_⟩
    cases tail with
    | done => exact .inl rfl
    | step next rest => exact .inr ⟨cell.order.1,next.order.1.trans_le rest.order⟩

theorem last_piece (s : HeldSites tab p q) (wide : p.point.1<q.point.1) :
    ∃i,Piece ((tokens s).map ready) i q ∧
      (i=p ∨ i.point.1∈Ioo p.point.1 q.point.1) := by
  induction s with
  | done => exact wide.false.elim
  | @step a b c cell tail ih =>
    by_cases lt : b.point.1<c.point.1
    · obtain ⟨i,found,eq|pos⟩ := ih lt
      · subst i
        exact ⟨_,found.lift (List.subset_cons_of_subset _ (List.Subset.refl _)),.inr ⟨cell.order.1,lt⟩⟩
      · exact ⟨_,found.lift (List.subset_cons_of_subset _ (List.Subset.refl _)),
          .inr ⟨cell.order.1.trans pos.1,pos.2⟩⟩
    · cases tail with
      | done => exact ⟨_,⟨_,List.mem_cons_self,rfl,rfl,rfl,rfl⟩,.inl rfl⟩
      | step next rest => exact (lt (next.order.1.trans_le rest.order)).elim

theorem interior_selected (geo : Exchange.Geometry S T H K) (lo : α.point=e.point)
    (hi : β.point=f.point) (neg : Ioo e.point.1 f.point.1 ⊆ reverseZone S T H)
    (pos : p.point.1∈Ioo α.point.1 β.point.1) :
    (signal p).crossing=false ∧ p.point∈upperVertices T := by
  cases p with
  | selected c => exact ⟨rfl,c.rays.vertex⟩
  | equality c =>
    let g : Exchange.Geometry T S K H :=
      ⟨by rw [Finset.union_comm]; exact geo.gp,geo.dis.symm,geo.back,geo.front⟩
    change c.point.1∈Ioo α.point.1 β.point.1 at pos
    obtain ⟨x,same⟩ := g.cross lo.symm hi.symm c (Ioo_subset_Icc_self pos)
    rw [lo,hi,←same] at pos
    have m := g.model e f α β lo.symm hi.symm
    exact ((show roof (UpperChain (discretize T H)) x.point.1<roof (UpperChain S) x.point.1 from neg pos).ne
      ((m.frontier_height x.facing (Ioo_subset_Icc_self pos)).symm.trans x.height)).elim

end Spine
end DCH.Merger.ReversePatch
