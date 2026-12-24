module
public import DCH.Unified.Merger.DisjointCoreWindow.Partition
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f : Heap} {s : Wide}
  {x : Data} {a : Anchors} {lo hi : Loc} {pkt : Word}

structure RowPlan (x : Data) (a : Anchors) (lo hi : Loc) (b flip : Bool)
    (xs : List Point) (J : Inputs) (G : Finset Point) : Prop where
  side : a.pivot.side = b
  other : (x.lane (!b)).map Loc.point = source J G (!b)
  current : ∃ l r, x.lane b = l ++ lo :: a.pivot :: hi :: r ∧
    ∀ vs : List Loc, vs.map Loc.point = packet flip b xs →
      ((l ++ [lo]) ++ vs ++ hi :: r).map Loc.point = source J G b
  lower : flip = true → [lowerLoc a.pivot].map Loc.point = packet flip b xs

theorem rowPlan (ready : PreparedWindow D r I K u cost b p pkt h f x a lo hi s)
    (edit : PerturbedEdit I K b p xs J G flip) : RowPlan x a lo hi b flip xs J G := by
  obtain ⟨_,_,live,_⟩ := ready.layout
  obtain ⟨same,pre,post,_,_,old,new⟩ := edit.sources
  obtain ⟨l,r,span⟩ := ready.near.span
  have pos : a.pivot ∈ x.lane b := by simp [span]
  refine ⟨lane_side live.graph pos,(ready.logic.sources _).trans same,⟨l,r,span,?_⟩,?_⟩
  · let L := (l ++ [lo]).map Loc.point
    let R := (hi :: r).map Loc.point
    have eq : (x.lane b).map Loc.point = L ++ real K b p :: R := by
      simp [span,L,R,ready.point]
    have eq' := (ready.logic.sources b).trans old
    have len : L.length = pre.length := by
      have hl : L.length < ((x.lane b).map Loc.point).length := by rw [eq];simp
      have hr : pre.length < ((x.lane b).map Loc.point).length := by rw [eq'];simp
      apply (simple_source ready.logic b).getElem_inj_iff (hi:=hl) (hj:=hr) |>.mp
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem,← List.getElem?_eq_getElem]
      exact (show ((x.lane b).map Loc.point)[L.length]? = some (real K b p) by
        rw [eq];simp).trans (by rw [eq'];simp)
    obtain ⟨left,right⟩ := List.append_inj (eq.symm.trans eq') len
    have tail : R = post := (List.cons.inj right).2
    intro vs pts
    rw [List.map_append,List.map_append,pts,new,← left,← tail]
  intro hit
  subst flip
  cases edit
  simp [lowerLoc,ready.point,real,packet]

end DCH.Unified.Merger.DisjointCoreWindow
