module

public import DCH.Parametric.LiftInsert
public import DCH.Parametric.LiftErase
import Mathlib.Tactic

/-! Align the symbolic and real report journals, including the
neighbor records of a deletion and all tickets of all transient carries. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.Lifted
open Kinetic Tournament ChainTree IntervalTree IntervalTree.Maintenance
open scoped Classical
abbrev sourcePoints (prev next : Option Point) (cs : List Piece) :=
  (prev.toList++next.toList++cs.flatMap Piece.points).toFinset

theorem reports_real (f : Point→Point) (tag : Point→ℕ) (η : ℝ) (prev next : Option Point) (cs : List Piece)
    (on : ∀ p∈sourcePoints prev next cs,f p=Perturb.lift (Perturb.serialError tag) η p) :
    (symbolicReports prev next cs).map (Sentinels.Symbolic.Report.real (Perturb.lift (Perturb.serialError tag) η) tag η)=
      reports (prev.map f) (next.map f) (cs.map (piece f)) := by
  let v := Perturb.lift (Perturb.serialError tag) η
  have lead : prev.map f=prev.map v := by cases prev with
    | none => rfl
    | some p => exact congrArg some (on p (by simp [sourcePoints]))
  have last : next.map f=next.map v := by cases next with
    | none => rfl
    | some p => exact congrArg some (on p (by simp [sourcePoints]))
  have chunks : (cs.map (piece f)).map Piece.points=(cs.map Piece.points).map (List.map v) := by
    simp only [List.map_map];apply List.map_congr_left;intro c mc
    change c.points.map f=c.points.map v
    exact List.map_congr_left fun p mp => on p (by simp only [sourcePoints,List.mem_toFinset,List.mem_append];exact Or.inr (List.mem_flatMap.mpr ⟨c,mc,mp⟩))
  unfold symbolicReports reports;rw [lead,last,chunks];exact (Sentinels.Symbolic.describe_real ..).1

theorem handles_map (f : Point≃Point) (tag : Point→ℕ) (ps : List Piece) :
    (ps.map (piece f)).flatMap (fun c => c.points.map (tag ∘ f.symm))=ps.flatMap (fun c => c.points.map tag) := by
  simp [List.flatMap_map,Function.comp_def,List.map_map]

def addSupport {σ rep dep} (a : Added (σ:=σ) rep dep) : Finset Point :=
  sourcePoints none none a.singleton.born ∪ a.joins.toFinset.biUnion (fun z => sourcePoints none none z.issued.born)

def eraseSupport {σ rep dep} (a : Removed (σ:=σ) rep dep) : Finset Point :=
  a.patch.elim ∅ (fun p => sourcePoints p.left p.right p.born)

theorem promotion_real (f : Point≃Point) (ticket tag : Point→ℕ) (η : ℝ) {a b : Promotion} (r : PromotionRep f a b)
    (on : ∀ p∈sourcePoints none none a.issued.born,f p=Perturb.lift (Perturb.serialError tag) η p) :
    (a.symbolic ticket).real (Perturb.lift (Perturb.serialError tag) η) tag η=b.call (ticket ∘ f.symm) := by
  have made := reports_real f tag η none none a.issued.born on
  simp only [Promotion.symbolic,Sentinels.Symbolic.Call.real,Promotion.call,retiredHandles,r.retired,r.born,
    List.flatMap_map,piece_points,List.map_map,Function.comp_def,Equiv.symm_apply_apply]
  exact congrArg (SecondaryCall.publish _) made

theorem add_real {σ rep dep} (f : Point≃Point) (ticket tag : Point→ℕ) (η : ℝ) {a b : Added (σ:=σ) rep dep} (r : AddRep f a b)
    (on : ∀ p∈addSupport a,f p=Perturb.lift (Perturb.serialError tag) η p) :
    (a.symbolic ticket).map (Sentinels.Symbolic.Call.real (Perturb.lift (Perturb.serialError tag) η) tag η)=b.calls (ticket ∘ f.symm) := by
  have first := reports_real f tag η none none a.singleton.born (fun p m => on p (Finset.mem_union_left _ m))
  have tail {as bs : List Promotion} (rel : List.Forall₂ (PromotionRep f) as bs) (inside : ∀ x∈as,x∈a.joins) :
      (as.map (Promotion.symbolic ticket)).map (Sentinels.Symbolic.Call.real (Perturb.lift (Perturb.serialError tag) η) tag η)=
        bs.map (Promotion.call (ticket ∘ f.symm)) := by
    induction rel with
    | nil => rfl
    | @cons x y xs ys head rest ih =>
      have one := promotion_real f ticket tag η head (fun p m => on p (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨x,List.mem_toFinset.mpr (inside x List.mem_cons_self),m⟩)))
      exact congrArg₂ List.cons one (ih (fun v m => inside v (List.mem_cons_of_mem _ m)))
  exact congrArg₂ List.cons (congrArg (SecondaryCall.publish []) (first.trans (congrArg (reports none none) r.born.symm)))
    (tail r.joins (fun _ m => m))

theorem erase_real {σ rep dep} (f : Point≃Point) (ticket tag : Point→ℕ) (η : ℝ) {a b : Removed (σ:=σ) rep dep} (r : DelRep f a b)
    (on : ∀ p∈eraseSupport a,f p=Perturb.lift (Perturb.serialError tag) η p) :
    (a.symbolic ticket).map (Sentinels.Symbolic.Call.real (Perturb.lift (Perturb.serialError tag) η) tag η)=b.calls (ticket ∘ f.symm) := by
  have tagged : (ticket ∘ f.symm) b.primary.point=ticket a.primary.point := by simp [r.point]
  have patches := r.patch
  cases e : a.patch with
  | none =>
    rw [e] at patches;cases e' : b.patch <;> rw [e'] at patches
    · simp only [Removed.symbolic,e,Removed.calls,e',Sentinels.Symbolic.Call.real,List.map_cons,List.map_nil,tagged]
    · cases patches
  | some z =>
    rw [e] at patches;cases e' : b.patch with
    | none => rw [e'] at patches;cases patches
    | some z' =>
      rw [e'] at patches
      obtain ⟨related⟩ := patches
      have on' : ∀ p∈sourcePoints z.left z.right z.born,f p=Perturb.lift (Perturb.serialError tag) η p := by simpa [eraseSupport,e] using on
      have made := reports_real f tag η z.left z.right z.born on'
      simp only [Removed.symbolic,e,Removed.calls,e',List.map_cons,List.map_nil,Sentinels.Symbolic.Call.real,
        patchNew,related.left,related.right,related.born,related.retired,handles_map,tagged,made]

end DCH.Parametric.Outer.Catalog.Lifted
