module
public import DCH.Unified.Merger.SpineFront.PinEffect
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open CutList Extract
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : ArchivePath.State}
  {x : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  (post : PostSlab root I J K G u b flip p xs h f s owned ext x a lo hi rows l r)

include post
theorem PostSlab.plan (edit : PerturbedEdit I K b p xs J G flip) :
    RowPlan x a lo hi b flip xs J G := by
  obtain ⟨_,_,_,live,_⟩ := post.input
  have point := post.point edit
  obtain ⟨same,pre,suffix,_,_,old,new⟩ := edit.sources
  obtain ⟨l,r,span⟩ := post.near.span
  have pos : a.pivot ∈ x.lane b := by simp [span]
  refine ⟨lane_side live.graph pos,(post.logical.sources _).trans same,⟨l,r,span,?_⟩,?_⟩
  · let L := (l ++ [lo]).map Loc.point
    let R := (hi :: r).map Loc.point
    have eq : (x.lane b).map Loc.point = L ++ real K b p :: R := by
      simp [span,L,R,point]
    have eq' := (post.logical.sources b).trans old
    have len : L.length = pre.length := by
      have hl : L.length < ((x.lane b).map Loc.point).length := by rw [eq];simp
      have hr : pre.length < ((x.lane b).map Loc.point).length := by rw [eq'];simp
      apply (simple_source post.logical b).getElem_inj_iff (hi:=hl) (hj:=hr) |>.mp
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem,← List.getElem?_eq_getElem]
      exact (show ((x.lane b).map Loc.point)[L.length]? = some (real K b p) by
        rw [eq];simp).trans (by rw [eq'];simp)
    obtain ⟨left,right⟩ := List.append_inj (eq.symm.trans eq') len
    have tail : R = suffix := (List.cons.inj right).2
    intro vs pts
    rw [List.map_append,List.map_append,pts,new,← left,← tail]
  intro hit
  subst flip
  cases edit
  simp [lowerLoc,point,real,packet]

variable {pre vs tail : List Loc}

theorem PostSlab.assigned_source
    (edit : PerturbedEdit I K b p xs J G flip)
    (old : x.lane b = pre ++ a.pivot :: tail)
    (pts : vs.map Loc.point = packet flip b xs) (gone : Finset Cut) (s : Store R_win 10) :
    ∀ᶠ τ in levels, ∀ d,
      let y := exteriorData x s b (pre ++ vs.map (assigned x lo a.pivot hi) ++ tail) gone
      (y.lane d).map (Loc.eval τ) = (painted τ J G).side d ∧ CurrentOwners τ y d := by
  have pt := post.point edit
  filter_upwards [edit.geometry,post.logical.cert,(post.decision edit).1] with τ geom cert owners
  intro d
  have dir := cert.directions d
  refine ⟨?_,current_owners old pts owners dir gone s⟩
  obtain ⟨step,_⟩ := geom
  by_cases e : d = b
  · subst d
    have point : a.pivot.eval τ = TieBookWrapper.winner τ I K p := by
      rw [Loc.eval,pt,TieBookWrapper.winner,Function.comp_apply,Tie.key,edit.pivot.2.1]
      cases b <;> by_cases m : p ∈ K <;> simp [real,TaggedPoint.eval,Tie.mark,m]
    rw [← point] at step
    have source := dir.source
    rw [old,List.map_append,List.map_cons] at source
    have inc := (BaseChain.of_canonical (step.legal.side_canonical b)).increasing
    rw [← source] at inc
    have off : a.pivot.eval τ ∉ pre.map (Loc.eval τ) := fun m =>
      ((List.pairwise_append.mp inc).2.2 _ m _ List.mem_cons_self).false
    have raw : (painted τ J G).side b =
        splice (a.pivot.eval τ) ((packet flip b xs).map (TaggedPoint.eval τ))
          ((painted τ I K).side b) := by rw [← step.result];cases b <;> rfl
    have patch : (vs.map (assigned x lo a.pivot hi)).map (Loc.eval τ) =
        (packet flip b xs).map (TaggedPoint.eval τ) := by rw [← pts,List.map_map,List.map_map];rfl
    simp only [exteriorData,ite_true,List.map_append,patch,raw,← source,splice_at _ _ _ _ off]
  simpa [exteriorData,e,ticket_other step e] using dir.source

end DCH.Unified.Merger.SpineFront
