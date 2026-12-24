module

public import DCH.IntervalTree.Rechunk
public import DCH.JoinDelete.Join
import Mathlib.Tactic

/-! Total created chunks in a deletion-only block lifetime. A rank
promotion starts a new lifetime. Inside it, once a line becomes a strict
upper vertex it stays a vertex until that line itself is deleted. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree
open JoinDelete Finset

theorem pack_count {α : Type*} (h : ℕ) (pos : 0 < h) (xs : List α) :
    (packList h xs).length*h ≤ xs.length+h := by
  let cs := packList h xs
  obtain ⟨content,valid⟩ := packList_spec h pos xs
  change cs.flatten = xs at content
  by_cases small : ∃ c ∈ cs, c.length < h
  · obtain ⟨c,hc,lo⟩ := small
    have sole : cs = [c] := ((valid c hc).2.2).resolve_left lo.not_ge
    change cs.length*h ≤ _; rw [sole]; simp
  · have sizes := List.sum_le_sum (l := cs) (f := fun _ => h) (g := List.length)
      (fun c hc => le_of_not_gt (fun lt => small ⟨c,hc,lt⟩))
    simp only [List.map_const',List.sum_replicate_nat,←List.length_flatten,content] at sizes
    change cs.length*h ≤ xs.length+h; omega

theorem cursor_chain (w : ChunkCursor Point) (S : Finset Point) (eq : w.old.flatten = UpperChain S) :
    UpperChain S = (w.beforeRev.reverse.flatten ++ w.left) ++ w.removed::(w.right ++ w.after.flatten) := by
  simpa [ChunkCursor.old,List.append_assoc] using eq.symm

theorem erased_chunks (w : ChunkCursor Point) (S : Finset Point) (eq : w.old.flatten = UpperChain S)
    (h : ℕ) (pos : 0 < h) :
    (w.repaired h (newlyVisible S (S.erase w.removed))).flatten = UpperChain (S.erase w.removed) := by
  have splice := chain_splice (T := S.erase w.removed) (S := S) (notMem_erase w.removed S)
    (upperClosure_mono (show (↑(S.erase w.removed) : Set Point) ⊆ S from erase_subset ..))
    (fun a ha hn => mem_erase.mpr ⟨hn,upperVertices_subset _ (mem_vertexFinset.mp ha)⟩) (cursor_chain w S eq)
  rw [ChunkCursor.repair_flatten _ _ pos]
  simpa [newlyVisible,List.append_assoc] using splice.symm

theorem fresh_credit (S : Finset Point) (p : Point) :
    (newlyVisible S (S.erase p)).length + ((S.erase p) \ vertexFinset (S.erase p)).card ≤
        (S \ vertexFinset S).card := by
  classical
  let T := S.erase p
  have fresh : (newlyVisible S T).toFinset = vertexFinset T \ vertexFinset S := by
    ext a; simp [newlyVisible]
  have nd := (upperChain_increasing T).imp (fun h e => h.ne (congrArg Prod.fst e))
  have nr : (newlyVisible S T).Nodup := nd.filter _
  have len : (newlyVisible S T).length = (vertexFinset T \ vertexFinset S).card := by
    rw [←fresh,List.toFinset_card_of_nodup nr]
  have disj : Disjoint (vertexFinset T \ vertexFinset S) (T \ vertexFinset T) := by
    rw [Finset.disjoint_left]; intro a ha hb; exact (mem_sdiff.mp hb).2 (mem_sdiff.mp ha).1
  have sub : (vertexFinset T \ vertexFinset S) ∪ (T \ vertexFinset T) ⊆ S \ vertexFinset S := by
    intro a ha
    rcases mem_union.mp ha with hl|hr
    · obtain ⟨hv,abs⟩ := mem_sdiff.mp hl
      exact mem_sdiff.mpr ⟨erase_subset _ _ (upperVertices_subset _ (mem_vertexFinset.mp hv)),abs⟩
    · obtain ⟨keep,abs⟩ := mem_sdiff.mp hr
      refine mem_sdiff.mpr ⟨erase_subset _ _ keep,fun old => abs (mem_vertexFinset.mpr ?_)⟩
      exact Merger.upperVertex_persists (upperClosure_mono (show (↑T : Set Point) ⊆ S from erase_subset ..))
        (mem_vertexFinset.mp old) keep
  have card := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint disj,←len] at card
  exact card

/-- The maintained pieces follow each deletion: a hidden line leaves the
partition alone and an exposed deletion streams only the repair window. -/
inductive ChunkRun (h : ℕ) : Finset Point → List (List Point) → ℕ → ℕ → Prop
  | start (B : Finset Point) : ChunkRun h B (packList h (UpperChain B)) (packList h (UpperChain B)).length 0
  | hidden (prev : ChunkRun h S cs n d) (p : Point) (mem : p ∈ S) (off : p ∉ UpperChain S) :
      ChunkRun h (S.erase p) cs n (d+1)
  | visible {w : ChunkCursor Point} (prev : ChunkRun h S w.old n d) :
      ChunkRun h (S.erase w.removed) (w.repaired h (newlyVisible S (S.erase w.removed)))
        (n+(packList h (w.changed (newlyVisible S (S.erase w.removed)))).length) (d+1)

theorem ChunkRun.partition {h S cs n d} (run : ChunkRun h S cs n d) (pos : 0 < h) :
    cs.flatten = UpperChain S ∧ WellPacked h cs := by
  induction run with
  | start B => exact packList_spec _ pos _
  | hidden prev p mem off ih =>
    rename_i S cs n d
    have eq := upperClosure_erase_of_not_vertex mem (fun hv => off (mem_upperChain.mpr hv))
    have verts : vertexFinset (S.erase p) = vertexFinset S := by
      ext a; simp only [mem_vertexFinset,upperVertices,eq]
    exact ⟨by simpa [UpperChain,verts] using ih.1,ih.2⟩
  | visible prev ih => exact ⟨erased_chunks _ _ ih.1 _ pos,ChunkCursor.well_repaired _ _ pos ih.2 _⟩

/-- The final live size plus deletions is the size at the beginning of
the lifetime. A hidden survivor pays just once when its activity appears
on the envelope and the replacement window first needs space for it. -/
theorem ChunkRun.birth_budget {h S cs n d} (run : ChunkRun h S cs n d) (pos : 0 < h) :
    n*h + (S \ vertexFinset S).card ≤ S.card+d+h+7*d*h := by
  induction run with
  | start B =>
    have len := pack_count h pos (UpperChain B)
    have subset : vertexFinset B ⊆ B := fun _ hp => upperVertices_subset _ (mem_vertexFinset.mp hp)
    rw [chain_length] at len
    have total := Finset.card_sdiff_add_card_eq_card subset
    simp; omega
  | hidden prev p mem off ih =>
    rename_i S cs n d
    have credit := fresh_credit S p
    have card := Finset.card_erase_add_one mem
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one] at *
    omega
  | visible prev ih =>
    rename_i S n d w
    have part := prev.partition pos
    have eq := cursor_chain w S part.1
    have member : w.removed ∈ S := upperVertices_subset _ (mem_upperChain.mp
      (eq ▸ (List.mem_append_right _ List.mem_cons_self)))
    have card := Finset.card_erase_add_one member
    have credit := fresh_credit S w.removed
    have span := w.changed_size h part.2 (newlyVisible S (S.erase w.removed))
    have count := pack_count h pos (w.changed (newlyVisible S (S.erase w.removed)))
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one] at *
    omega

end DCH.IntervalTree
