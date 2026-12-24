module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Move
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical


def view (back : Bool) (xs : List Item) := if back then xs.reverse else xs

@[simp] theorem view_length (back : Bool) (xs : List Item) :
    (view back xs).length = xs.length := by cases back <;> simp [view]

theorem view_cons (back : Bool) (m : Item) (xs : List Item) :
    view back (m :: xs) = atEnd back (view back xs) m := by
  cases back <;> simp [view, atEnd]

theorem view_snoc (back : Bool) (m : Item) (xs : List Item) :
    view back (xs ++ [m]) = atEnd (!back) (view back xs) m := by
  cases back <;> simp [view, atEnd]

def peelLoop (back : Bool) := repeatWhileNeq srcItem stopReg gReg (moveRoutine back)

theorem peelLoop_runs {back : Bool} {s : Mem} {f : Rows} {phi : ℕ}
    (done todo rest : List Item) (ne : rest ≠ [])
    (part : Partition back (view back (todo ++ rest)) (view back done) phi f s)
    (stop : s.reg stopReg = endWord back (view back rest))
    (nd : ((todo ++ rest).map Item.addr).Nodup)
    (sort : List.Pairwise (· < ·) ((view back (done ++ todo)).map Item.key)) :
    ∃ t phi' k, (peelLoop back).Runs s t k
        (f.keys.card + 2 * (done.length + todo.length + rest.length) + 1) ∧
      Partition back (view back rest) (view back (done ++ todo)) phi' f t ∧
      k + C_pot_join * phi' ≤ C_pot_join * phi + moveCost * todo.length + 1 := by
  induction todo generalizing s phi done with
  | nil =>
    simp only [List.nil_append] at part
    have eq := part.src.trans stop.symm
    have run : (peelLoop back).Runs s s 1 s.size := whileNeq_done eq
    refine ⟨s, phi, 1, run.mono le_rfl ?_, by simpa using part, by simp; omega⟩
    have := part.size
    simp only [view_length, List.length_nil] at *
    omega
  | cons m todo ih =>
    rw [List.cons_append, view_cons] at part
    have more : view back (todo ++ rest) ≠ [] := by
      have := List.length_pos_iff.mpr ne
      intro eq
      have h := congrArg List.length eq
      simp only [view_length, List.length_append, List.length_nil] at h; omega
    have go : s.reg srcItem ≠ s.reg stopReg := by
      obtain ⟨z, zs, rfl⟩ := List.exists_cons_of_ne_nil ne
      rw [part.src, stop, view_cons, atEnd_word, atEnd_word]
      simp only [List.cons_append, List.map_cons, List.nodup_cons] at nd
      exact fun h => nd.1 (by simp [List.map_append, Word.ptr.inj h])
    have lt : ∀ y ∈ view back done, if back then m.key < y.key else y.key < m.key := by
      cases back
      · simp only [view, Bool.false_eq_true, ↓reduceIte, List.map_append, List.map_cons] at sort ⊢
        exact fun y hy => (List.pairwise_append.mp sort).2.2 _ (List.mem_map_of_mem hy)
          _ (List.mem_cons_self ..)
      · simp only [view, ↓reduceIte, List.reverse_append, List.reverse_cons,
          List.map_append, List.map_singleton] at sort ⊢
        exact fun y hy => (List.pairwise_append.mp sort).2.2 _ (by simp) _ (List.mem_map_of_mem hy)
    obtain ⟨u,q,w,body,next,st,cost⟩ := moveRoutine_runs part more lt
    rw [← view_snoc] at next
    have eq : done ++ [m] ++ todo = done ++ m :: todo := by simp
    obtain ⟨t,z,k,tail,last,hw⟩ := ih (done ++ [m]) next (st.trans stop)
      (List.nodup_cons.mp nd).2 (by rwa [eq])
    rw [eq] at last
    have full := whileNeq_step go body tail
    refine ⟨t,z,_,full.mono le_rfl ?_,last,?_⟩
    · have ss := part.size
      have us := next.size
      simp only [atEnd_length, view_length, List.length_append, List.length_nil,
        List.length_cons] at ss us ⊢
      omega
    · rw [List.length_cons, Nat.mul_succ]; omega
