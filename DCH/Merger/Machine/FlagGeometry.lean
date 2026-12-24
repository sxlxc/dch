module

public import DCH.Merger.Machine.FlagRun
public import DCH.Merger.Machine.SharedHandle
import Mathlib.Tactic

/-! Connect physical visibility flags to the mathematical set
difference reported by a two-source merger, independently of ties
between source occurrences. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.VisibleFlags
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice MarkStorage
open scoped Classical

def row (seen : List Point) (loc : Point → ℕ) (q : Cell) : Row := ⟨q.addr,loc q.point,decide (q.point∈seen)⟩

theorem reports (old : List Point) (loc : Point → ℕ) (xs : List Cell) :
    ordered (xs.map (row old loc)) = ((xs.map Cell.point).filter fun x => decide (x∉old)).map loc := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    by_cases mem : q.point∈old <;> simp [ordered,row,mem] at ih ⊢ <;> exact ih

theorem mark_all (dir : ℕ) (base : Storage) (xs : List Row) (v : Valid base dir xs)
    (unique : (xs.map Row.handle).Nodup) (apart : (xs.map Row.handle).Disjoint (xs.map Row.shell)) :
    ∀ r∈xs, FingerTree.Code.read (marked base xs) r.handle 2=some (.ptr r.handle) := by
  induction xs generalizing base with
  | nil => simp
  | cons z zs ih =>
    have dis : z.handle∉zs.map Row.shell := fun h => apart List.mem_cons_self (.tail _ h)
    let k := stepBase base z
    have val' : Valid k dir zs := by
      unfold k stepBase; split
      · exact v.tail
      · exact v.after_mark (List.nodup_cons.mp unique).1 dis
    have root : FingerTree.Code.read k z.handle 2=some (.ptr z.handle) := by
      by_cases h : z.seen
      · simpa [k,stepBase,word,h] using (v z List.mem_cons_self).2.2
      · simp [k,stepBase,mark,set_read (v.live List.mem_cons_self),h]
    intro r mem
    change FingerTree.Code.read (marked k zs) r.handle 2=_
    rcases List.mem_cons.mp mem with rfl|mem
    · rw [marked_read (fun y h => val'.live h) _ 2 (.inr (List.nodup_cons.mp unique).1)]; exact root
    · exact ih k val' (List.nodup_cons.mp unique).2 (fun i hi hj => apart (.tail _ hi) (.tail _ hj)) r mem

theorem Thread.copy {h k : Storage} {root xs} (src : Thread h root xs)
    (read : ∀ i f, (f=0 ∨ f=1 ∨ f=8) → FingerTree.Code.read k i f=FingerTree.Code.read h i f) : Thread k root xs := by
  have f := src.forward.copy (fun a _ => read a 1 (by decide))
  refine ⟨f,src.backward.copy (fun a _ => read a 8 (by decide)),src.unique,build_chain _ f.2 ?_⟩
  intro q hq
  obtain ⟨shell,b,lk,x,y⟩ := Chain.hasPayload src.cells hq
  have h0 : FingerTree.Code.read h q.base 0=some (.scalar q.point.1) := by simp [FingerTree.Code.read,lk,x]
  have h1 : FingerTree.Code.read h q.base 1=some (.scalar q.point.2) := by simp [FingerTree.Code.read,lk,y]
  obtain ⟨r,lr,x'⟩ := fetch ((read q.base 0 (by decide)).trans h0)
  exact ⟨(read q.addr 0 (by decide)).trans shell,r,lr,x',by simpa [FingerTree.Code.read,lr] using (read q.base 1 (by decide)).trans h1⟩

end DCH.Merger.Physical.VisibleFlags
