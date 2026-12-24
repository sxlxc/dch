module

public import DCH.Parametric.TraceVolume
public import DCH.IntervalTree.MixedBudget

/-! The transactions actually run by an outer insertion or erasure.
Every listed call uses the physical primary receipt's identifiers and
the repaired chunk windows. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic IntervalTree IntervalTree.Maintenance Cslib.Algorithms.Lean
open scoped Classical

def Promotion.call (tag : Point→ℕ) (z : Promotion) : SecondaryCall :=
  .publish (retiredHandles tag z) (reports none none z.issued.born)

def Added.calls {σ rep dep} (tag : Point→ℕ) (z : Added (σ:=σ) rep dep) : List SecondaryCall :=
  .publish [] (reports none none z.singleton.born)::z.joins.map (Promotion.call tag)

def Removed.calls {σ rep dep} (tag : Point→ℕ) (z : Removed (σ:=σ) rep dep) : List SecondaryCall :=
  match z.patch with
  | none => [.erase (tag z.primary.point)]
  | some pat => [.publish (pat.retired.flatMap (fun c => c.points.map tag)) (patchNew pat),.erase (tag z.primary.point)]

theorem publish_calls {V E} (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ) (j : ℕ)
    (s : Mutable V) (changes : List Promotion) :
    (SecondaryCall.run hp point tag j s (changes.map (Promotion.call tag))).ret=
      (publishAll hp point tag (degree j) s changes).ret := by
  induction changes generalizing s with | nil => rfl | cons c cs ih => exact ih _

theorem Added.applied {V E σ rep dep} (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ) (j : ℕ)
    (s : Mutable V) (z : Added (σ:=σ) rep dep) :
    (SecondaryCall.run hp point tag j s (z.calls tag)).ret=(applyAdded hp point tag (degree j) s z).ret :=
  publish_calls ..

theorem Removed.applied {V E σ rep dep} (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ) (j : ℕ)
    (s : Mutable V) (z : Removed (σ:=σ) rep dep) :
    (SecondaryCall.run hp point tag j s (z.calls tag)).ret=(applyRemoved hp point tag (degree j) s z).ret := by
  cases e : z.patch <;> simp only [calls,applyRemoved,e] <;> rfl

theorem pieces_handles (tag : Point→ℕ) (ps : List Piece) :
    (ps.flatMap (fun c => c.points.map tag)).length=lineCount ps := by
  simp [lineCount,List.length_flatMap]

theorem reports_length (left right : Option Point) (ps : List Piece) : (reports left right ps).length=ps.length := by
  induction ps generalizing left with
  | nil => rfl
  | cons p ps ih => simp only [reports_cons,List.length_cons,ih]

theorem Promotion.measures (tag : Point→ℕ) (z : Promotion) :
    (z.call tag).chunks=z.issued.born.length ∧ (z.call tag).volume tag=(z.old.map lineCount).sum+lineCount z.issued.born ∧
    (z.call tag).erased=0 := by
  refine ⟨reports_length ..,?_,rfl⟩
  change (retiredHandles tag z).length+(reportHandles tag (reports none none z.issued.born)).length=_
  rw [handles_reports,pieces_handles]
  simp [retiredHandles,List.length_flatMap,lineCount]
  exact congrArg (fun f => (z.old.map f).sum) (funext fun xs => by simp [lineCount,List.length_flatMap])

theorem Added.measures {σ rep dep} (tag : Point→ℕ) (z : Added (σ:=σ) rep dep) :
    ((z.calls tag).map SecondaryCall.chunks).sum=z.issues ∧
    ((z.calls tag).map (SecondaryCall.volume tag)).sum=z.volume ∧ ((z.calls tag).map SecondaryCall.erased).sum=0 := by
  have chunk (ps : List Promotion) : ((ps.map (Promotion.call tag)).map SecondaryCall.chunks).sum=issued ps := by
    simp [List.map_map,Function.comp_def,Promotion.measures,issued]
  have vol (ps : List Promotion) : ((ps.map (Promotion.call tag)).map (SecondaryCall.volume tag)).sum=flow ps := by
    simp [List.map_map,Function.comp_def,Promotion.measures,flow]
  have del_ (ps : List Promotion) : ((ps.map (Promotion.call tag)).map SecondaryCall.erased).sum=0 := by
    induction ps with | nil => rfl | cons p ps ih => simpa only [List.map_cons,List.sum_cons,(p.measures tag).2.2,Nat.zero_add] using ih
  simp only [calls,List.map_cons,List.sum_cons,SecondaryCall.chunks,SecondaryCall.erased,SecondaryCall.volume,
    List.length_nil,Nat.zero_add,reports_length,handles_reports,pieces_handles,chunk,vol,del_]
  exact ⟨rfl,rfl,trivial⟩

theorem Removed.measures {σ rep dep} (tag : Point→ℕ) (z : Removed (σ:=σ) rep dep) :
    ((z.calls tag).map SecondaryCall.chunks).sum=z.issues ∧
    ((z.calls tag).map (SecondaryCall.volume tag)).sum=z.volume ∧ ((z.calls tag).map SecondaryCall.erased).sum=1 := by
  cases ep : z.patch <;> simp [calls,issues,volume,ep,SecondaryCall.chunks,SecondaryCall.erased,SecondaryCall.volume,
    patchNew,reports_length,handles_reports,lineCount]

end DCH.Parametric.Outer.Catalog
