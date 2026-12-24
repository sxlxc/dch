module

public import DCH.IntervalTree.EnvelopeChunks
public import DCH.JoinDelete.Propagate
import Mathlib.Tactic

/-! Local rechunking on an exposed deletion. A marked cursor gives the
two adjacent chunks when present. Always including them uses at most
three old chunks and avoids an undersized replacement fragment. -/

@[expose] public section
namespace DCH.IntervalTree
variable {α : Type*}

def WellPacked (h : ℕ) (cs : List (List α)) :=
  ∀ c ∈ cs, 0 < c.length ∧ c.length < 2*h ∧ (h ≤ c.length ∨ cs = [c])

def packList (h : ℕ) (xs : List α) : List (List α) := (xs.foldl (Chunks.push h) Chunks.empty).finish

theorem packList_spec (h : ℕ) (pos : 0 < h) (xs : List α) :
    (packList h xs).flatten = xs ∧ WellPacked h (packList h xs) := by
  have packed := Chunks.pack h pos xs
  exact ⟨packed.1,fun c hc => ⟨(packed.2.1 _ hc).1,(packed.2.1 _ hc).2,packed.2.2.1 _ hc⟩⟩

structure ChunkCursor (α : Type*) where
  beforeRev : List (List α)
  left : List α
  removed : α
  right : List α
  after : List (List α)

namespace ChunkCursor

def old (w : ChunkCursor α) := w.beforeRev.reverse ++ (w.left ++ w.removed::w.right)::w.after

def changed (w : ChunkCursor α) (fresh : List α) :=
  w.beforeRev.headD [] ++ w.left ++ fresh ++ w.right ++ w.after.headD []

def repaired (w : ChunkCursor α) (h : ℕ) (fresh : List α) :=
  w.beforeRev.tail.reverse ++ packList h (w.changed fresh) ++ w.after.tail

theorem repair_flatten (w : ChunkCursor α) (h : ℕ) (pos : 0 < h) (fresh : List α) :
    (w.repaired h fresh).flatten = w.beforeRev.reverse.flatten ++ w.left ++ fresh ++ w.right ++ w.after.flatten := by
  simp only [repaired,List.flatten_append,(packList_spec h pos _).1,changed]
  cases w.beforeRev <;> cases w.after <;> simp [List.append_assoc]

private theorem old_members (w : ChunkCursor α) (h : ℕ) (ok : WellPacked h w.old) :
    (∀ c ∈ w.beforeRev, h ≤ c.length ∧ c.length < 2*h) ∧
    (∀ c ∈ w.after, h ≤ c.length ∧ c.length < 2*h) ∧ w.left.length+w.right.length < 2*h := by
  have big (c : List α) (hc : c ∈ w.old) (len : 1 < w.old.length) : h ≤ c.length ∧ c.length < 2*h := by
    obtain ⟨_,cap,large|sole⟩ := ok c hc
    · exact ⟨large,cap⟩
    · simp [sole] at len
  have lc := ok (w.left++w.removed::w.right) (by simp [old])
  have count : w.old.length = w.beforeRev.length+w.after.length+1 := by simp [old]; omega
  refine ⟨?_,?_,by simp at lc; omega⟩
  · intro c hc
    have ne := List.ne_nil_of_mem hc
    exact big c (by simp [old,hc]) (by have := List.length_pos_iff.mpr ne; omega)
  · intro c hc
    have ne := List.ne_nil_of_mem hc
    exact big c (by simp [old,hc]) (by have := List.length_pos_iff.mpr ne; omega)

theorem changed_size (w : ChunkCursor α) (h : ℕ) (ok : WellPacked h w.old) (fresh : List α) :
    (w.changed fresh).length ≤ fresh.length + 6*h := by
  obtain ⟨pre,post,cap⟩ := old_members w h ok
  have bound (cs : List (List α)) (allSmall : ∀ c ∈ cs, h ≤ c.length ∧ c.length < 2*h) :
      (cs.headD []).length ≤ 2*h := by
    cases cs with
    | nil => simp
    | cons c cs => exact (allSmall _ List.mem_cons_self).2.le
  have l := bound _ pre
  have r := bound _ post
  simp only [changed,List.length_append]; omega

theorem well_repaired (w : ChunkCursor α) (h : ℕ) (pos : 0 < h) (ok : WellPacked h w.old) (fresh : List α) :
    WellPacked h (w.repaired h fresh) := by
  obtain ⟨pre,post,_⟩ := old_members w h ok
  have pack := packList_spec h pos (w.changed fresh)
  intro c hc
  simp only [repaired,List.mem_append,List.mem_reverse] at hc
  rcases hc with (left|center)|right
  · have bounds := pre c (List.mem_of_mem_tail left)
    exact ⟨pos.trans_le bounds.1,bounds.2,Or.inl bounds.1⟩
  · obtain ⟨lo,hi,large|sole⟩ := pack.2 c center
    · exact ⟨lo,hi,Or.inl large⟩
    · refine ⟨lo,hi,?_⟩
      have len : c = w.changed fresh := by simpa [sole] using pack.1
      cases hl : w.beforeRev with
      | cons a as =>
        left; have big := (pre a (by simp [hl])).1
        rw [len]; simp [changed,hl]; omega
      | nil =>
        cases hr : w.after with
        | cons a as =>
          left; have big := (post a (by simp [hr])).1
          rw [len]; simp [changed,hr]; omega
        | nil => right; simp [repaired,hl,hr,sole]
  · have bounds := post c (List.mem_of_mem_tail right)
    exact ⟨pos.trans_le bounds.1,bounds.2,Or.inl bounds.1⟩

end ChunkCursor
end DCH.IntervalTree
