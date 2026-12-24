module

public import DCH.IntervalTree.ReportTransaction
import Mathlib.Tactic

/-! The stored report at each line is the last published record. This
tracks the actual bounds used by later B-tree split comparisons. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Maintenance
open Parametric Cslib.Algorithms.Lean
open scoped Classical
variable {H : Type} {D : ℕ → ℕ}

def afterBounds (b : BucketMemory.Bounds) : List Edit → BucketMemory.Bounds
  | [] => b
  | (i,z)::xs => afterBounds (fun j => if j=i then z.elim (0,0) Target.chunk else b j) xs

theorem bounds_append (b : BucketMemory.Bounds) (xs ys : List Edit) :
    afterBounds b (xs++ys)=afterBounds (afterBounds b xs) ys := by
  induction xs generalizing b with | nil => rfl | cons x xs ih => exact ih _

theorem writes_fields (hp : VerticalHeap H D) (point : ℕ → Point) (s : Mutable H) (xs : List Edit) :
    let out := (writeAll hp point s xs).ret
    out.endpoints=s.endpoints ∧ out.bounds=afterBounds s.bounds xs := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons e xs ih => exact ih _

theorem report_fields (hp : VerticalHeap H D) (point : ℕ → Point) (tag : Point → ℕ) (s : Mutable H) (r : Payload) :
    let out := (writeChunk hp point tag s r.range r.arcs).ret
    out.endpoints=s.endpoints ∧ out.bounds=afterBounds s.bounds (resolve s tag r) := by
  cases home : (location s (Sentinels.encode r.range.lo) (Sentinels.encode r.range.hi)).ret with
  | none => simp [writeChunk,resolve,home,afterBounds]
  | some u => simpa [writeChunk,resolve,home] using writes_fields hp point s (blockEdits tag r.range u r.arcs)

theorem reports_fields (hp : VerticalHeap H D) (point : ℕ → Point) (tag : Point → ℕ) (s : Mutable H) (rs : List Payload) :
    let out := (writeReports hp point tag s rs).ret
    out.endpoints=s.endpoints ∧ out.bounds=afterBounds s.bounds (rs.flatMap (resolve s tag)) := by
  induction rs generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons r rs ih =>
    let mid := (writeChunk hp point tag s r.range r.arcs).ret
    obtain ⟨same,fields⟩ := report_fields hp point tag s r
    obtain ⟨eq,out⟩ := ih mid
    have place : resolve mid tag=resolve s tag := by funext a; simp [resolve,location,mid,same]
    rw [place,show mid.bounds=_ from fields] at out
    exact ⟨eq.trans same,out.trans (bounds_append ..).symm⟩

theorem transaction_fields (hp : VerticalHeap H D) (point : ℕ → Point) (tag : Point → ℕ) (g : ℕ) (s : Mutable H)
    (retire : List ℕ) (rs : List Payload) :
    let mid := (keys hp g point s (endpointStream rs)).ret
    let edits := retiredRows retire ++ rs.flatMap (resolve mid tag)
    (transact hp point tag g s retire rs).ret.bounds=afterBounds mid.bounds edits := by
  let mid := (keys hp g point s (endpointStream rs)).ret
  let t := (writeAll hp point mid (retiredRows retire)).ret
  obtain ⟨eq,r⟩ := writes_fields hp point mid (retiredRows retire)
  have place : resolve t tag=resolve mid tag := by funext a; simp [resolve,location,t,eq]
  have field := (reports_fields hp point tag t rs).2
  rw [place,show t.bounds=_ from r] at field
  exact field.trans (bounds_append ..).symm

/-- The last record appearing for a handle determines its home,
geometric bounds and activity. Without a record all three are preserved. -/
theorem last_record (i : ℕ) (xs : List Edit) (c : ℕ → Option ℕ) (b : BucketMemory.Bounds) (A : ℕ → Set ℝ) :
    (i ∉ xs.map Prod.fst ∧ afterHomes c xs i=c i ∧ afterBounds b xs i=b i ∧ afterActivity A xs i=A i) ∨
    (∃ d, (i,d) ∈ xs ∧ afterHomes c xs i=d.map (fun t => t.placement.node) ∧
      afterBounds b xs i=d.elim (0,0) Target.chunk ∧ afterActivity A xs i=activityOf d) := by
  induction xs generalizing c b A with
  | nil => exact .inl ⟨by simp,rfl,rfl,rfl⟩
  | cons e xs ih =>
    obtain ⟨j,d⟩ := e
    rcases ih (Function.update c j (d.map (fun t => t.placement.node))) (fun k => if k=j then d.elim (0,0) Target.chunk else b k)
       (Function.update A j (activityOf d)) with ⟨off,same,bound,active⟩|⟨z,hz,home,fields,line⟩
    · by_cases eq : i=j
      · subst j
        exact .inr ⟨d,List.mem_cons_self,by simpa [afterHomes] using same,by simpa [afterBounds] using bound,by simpa [afterActivity] using active⟩
      · exact .inl ⟨by simp [eq,off],by simpa [afterHomes,eq] using same,by simpa [afterBounds,eq] using bound,by simpa [afterActivity,eq] using active⟩
    · exact .inr ⟨z,List.mem_cons_of_mem _ hz,home,fields,line⟩

end DCH.IntervalTree.Maintenance
