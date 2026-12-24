module

public import DCH.Merger.CandidateWindow
import Mathlib.Tactic

/-! Recover the old observations after a splice by two pointer comparisons. All nonadjacent observations on the surviving rows agree with the updated source. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open OracleArray Overlay Historical
open scoped Classical


namespace Gaps
open CandidateWindow

def delta (a b : ℕ) (l h : Row) (new_ : ℕ → Option Row) (i : ℕ) :=
  if i=a then some l else if i=b then some h else new_ i

private theorem equal_entries {α β : Type} {xs : List α} {f g : α→β}
    (same : xs.map f=xs.map g) {x : α} (mem : x∈xs) : f x=g x := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
  simpa [List.getElem?_eq_getElem hi] using congrArg (fun l => l[i]?) same

theorem delta_sound {a z b i : ℕ} {front fresh tail : List ℕ}
    {lo p hi : Point} {l r : Option Point} {src dst : ℕ → Option Row}
    {left mid right : List Row}
    (uniq : (front++[a,z,b]++tail).Nodup)
    (low : left.length=front.length) (high : right.length=tail.length)
    (old : (front++[a,z,b]++tail).map src=
      (left++rows l r [lo,p,hi]++right).map some)
    (now : (front++(a::fresh)++b::tail).map dst=(left++mid++right).map some)
    (address : i∈front++[a,z,b]++tail) (avoid : ∀w,src i=some w → w.point≠p) :
    delta a b (raw l lo (some p)) (raw (some p) hi r) dst i=src i := by
  simp only [List.map_append,List.append_assoc] at now old
  obtain ⟨oldL,old_⟩ := List.append_inj old (by simpa using low.symm)
  obtain ⟨newL,new_⟩ := List.append_inj now (by simpa using low.symm)
  simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append,rows,List.head?_cons,
    List.head?_nil,Option.or, List.cons.injEq] at old_
  obtain ⟨first,center,last,oldR⟩ := old_
  rw [List.map_cons,List.cons_append] at new_
  have newR : tail.map dst=right.map some := by
    have e : ([dst a]++fresh.map dst++[dst b])++tail.map dst=mid.map some++right.map some := by
      simpa [List.append_assoc] using new_
    exact List.append_inj_right' e (by simp [high])
  have skip : i∈front ∨ i∈tail → i≠a ∧ i≠b := by
    intro far
    obtain ⟨head,_,sep⟩ := List.nodup_append.mp uniq
    rcases far with h|h
    · have dis := (List.nodup_append.mp head).2.2
      exact ⟨dis i h a (by simp),dis i h b (by simp)⟩
    · exact ⟨Ne.symm (sep a (by simp) i h),Ne.symm (sep b (by simp) i h)⟩
  have diff : b≠a := by
    have ok := (List.nodup_append.mp (List.nodup_append.mp uniq).1).2.1
    simp at ok
    exact Ne.symm ok.1.2
  rcases List.mem_append.mp address with h|h
  · rcases List.mem_append.mp h with h|h
    · obtain ⟨u,v⟩ := skip (.inl h)
      simpa [delta,u,v] using equal_entries (newL.trans oldL.symm) h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl
      · simp [delta,first]
      · exact (avoid _ center rfl).elim
      · simp [delta,diff,last]
  · obtain ⟨u,v⟩ := skip (.inr h)
    simpa [delta,u,v] using equal_entries (newR.trans oldR.symm) h

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
