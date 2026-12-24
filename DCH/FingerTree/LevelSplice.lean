module

public import DCH.FingerTree.Neighbors
import Mathlib.Tactic

/-! Splicing a consecutive block into a doubly linked level preserves the
whole ordered level, even for an empty replacement or absent exterior links.
The caller supplies neighboring addresses; only these and the new block are
written. -/

@[expose] public section
namespace DCH.FingerTree.Level
variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
theorem segment_append (m : Heap ι) (p q : Option ι) (l r : List ι) :
    Segment m p q (l++r) ↔
      Segment m p (r.head?.or q) l ∧ Segment m (l.getLast?.or p) q r := by
  induction l generalizing p with
  | nil => simp [Segment]
  | cons a l ih =>
    simp only [List.cons_append,Segment,ih,List.head?_append,List.getLast?_cons]
    cases l <;> simp [Segment,and_assoc]

omit [DecidableEq ι] in
theorem Segment.changeLast {m n : Heap ι} {p q q' : Option ι} {xs : List ι}
    (ok : Segment m p q xs) (unique : xs.Nodup)
    (last : ∀ u, xs.getLast? = some u → n u = {m u with next := q'})
    (rest : ∀ u ∈ xs, xs.getLast? ≠ some u → n u = m u) : Segment n p q' xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons a l ih =>
    rcases l with _ | ⟨b,l⟩
    · have := last a rfl
      exact ⟨by rw [this,ok.1]; rfl,trivial⟩
    · let tail := b::l
      have hh : (a::tail).getLast? = tail.getLast? := rfl
      have na := (List.nodup_cons.mp unique).1
      have no : (a::tail).getLast? ≠ some a := by
        rw [hh]
        intro h
        obtain ⟨w,hw⟩ := List.getLast?_eq_some_iff.mp h
        exact na (show a ∈ tail by rw [hw]; simp)
      refine ⟨(rest a (by simp) no).trans ok.1,?_⟩
      apply ih ok.2 (List.nodup_cons.mp unique).2
      · exact fun u hu => last u (hh.trans hu)
      · exact fun u hu hu' => rest u (List.mem_cons_of_mem _ hu) (fun h => hu' (hh.symm.trans h))

omit [DecidableEq ι] in
theorem Segment.changeFirst {m n : Heap ι} {p p' q : Option ι} {xs : List ι}
    (ok : Segment m p q xs) (unique : xs.Nodup)
    (head : ∀ u, xs.head? = some u → n u = {m u with prev := p'})
    (rest : ∀ u ∈ xs, xs.head? ≠ some u → n u = m u) : Segment n p' q xs := by
  cases xs with
  | nil => trivial
  | cons a l =>
    refine ⟨by rw [head a rfl,ok.1],ok.2.congr ?_⟩
    intro u hu
    exact rest u (List.mem_cons_of_mem _ hu) (fun h => (List.nodup_cons.mp unique).1 ((Option.some.inj h) ▸ hu))

theorem spliceSegment (heap : Heap ι) (left removed block right : List ι)
    (old : Segment heap none none (left++removed++right))
    (fresh : (left++block++right).Nodup) :
    Segment (run (edits left.getLast? right.head? block) heap) none none (left++block++right) := by
  let p := left.getLast?
  let q := right.head?
  let new := run (edits p q block) heap
  have hf := List.nodup_append.mp fresh
  obtain ⟨hl,hb,hlb⟩ := List.nodup_append.mp hf.1
  have hr := hf.2.1
  have hL {u} (hu : p = some u) : u ∈ left := by
    obtain ⟨w,hw⟩ := List.getLast?_eq_some_iff.mp hu
    rw [hw]; simp
  have hR {u} (hu : q = some u) : u ∈ right := by
    obtain ⟨w,hw⟩ := List.head?_eq_some_iff.mp hu
    rw [hw]; simp
  have apart {a b} (ha : a ∈ left) (hb : b ∈ right) : a ≠ b :=
    fun eq => (hf.2.2 _ (List.mem_append_left _ ha) _ hb eq)
  have edit := splice_ok heap p q block hb
    (fun a ha hb' => hlb _ (hL ha) _ hb' rfl)
    (fun b he hi => hf.2.2 _ (List.mem_append_right _ hi) _ (hR he) rfl)
    (fun _ ha _ hb => apart (hL ha) (hR hb))
  have ol := (segment_append heap none none left (removed++right)).mp
    (List.append_assoc .. ▸ old)
  have oR := (segment_append heap none none (left++removed) right).mp old
  apply (segment_append new none none (left++block) right).mpr
  constructor
  · apply (segment_append new none (right.head?.or none) left block).mpr
    constructor
    · apply ol.1.changeLast hl
      · intro u hu
        simpa [q] using edit.prev u hu
      · intro u hu hn
        exact edit.outside u hn (fun hr => apart hu (hR hr) rfl) (fun hb => hlb _ hu _ hb rfl)
    · simpa [p,q,new] using edit.inside
  · apply oR.2.changeFirst hr
    · intro u hu
      simpa [p,List.getLast?_append] using edit.next u hu
    · intro u hu hn
      exact edit.outside u (fun hp => apart (hL hp) hu rfl) hn
        (fun hb => hf.2.2 _ (List.mem_append_right _ hb) _ hu rfl)

end DCH.FingerTree.Level
