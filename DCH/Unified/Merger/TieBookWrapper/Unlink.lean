module
public import DCH.Unified.Merger.TieBookWrapper.Base
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TieBookWrapper
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open scoped Classical

-- Field-three version of JoinDelete.DLL.unlink_mid for the public locator layout.
theorem unlink3 {α : Type} {mkRowFn : α → Option ℕ → Option ℕ → Fin 10 → Word}
    (hupd1 : ∀ x n n' p, Function.update (mkRowFn x n p) 3 (optPtr n') = mkRowFn x n' p)
    (hupd2 : ∀ x n p p', Function.update (mkRowFn x n p) 2 (optPtr p') = mkRowFn x n p')
    {h : Rows 10} {headOpt : Option ℕ} {A B : List (ℕ × α)} {a : ℕ} {x : α}
    (hd : DLL mkRowFn h none headOpt (A ++ (a, x) :: B)) :
    let cPrev := A.getLast?.map Prod.fst; let cNext := B.head?.map Prod.fst
    DLL mkRowFn ((updField (updField h cPrev 3 (optPtr cNext)) cNext 2 (optPtr cPrev)).erase a) none ((A ++ B).head?.map Prod.fst) (A ++ B) := by
  dsimp only
  obtain ⟨_, hnd, hkeys, hlk⟩ := DLL_iff.mp hd
  have hndSplit : (A.map Prod.fst).Nodup ∧ (a ∉ B.map Prod.fst ∧ (B.map Prod.fst).Nodup) ∧
      (∀ y ∈ A.map Prod.fst, y ≠ a ∧ ∀ z ∈ B.map Prod.fst, y ≠ z) := by
    rw [List.map_append, List.map_cons, List.nodup_append] at hnd
    refine ⟨hnd.1, List.nodup_cons.mp hnd.2.1, fun y hy => ⟨hnd.2.2 y hy a (List.Mem.head _),
      fun z hz => hnd.2.2 y hy z (List.Mem.tail _ hz)⟩⟩
  have haNotA : a ∉ A.map Prod.fst := fun hm => (hndSplit.2.2 a hm).1 rfl
  have haNotB : a ∉ B.map Prod.fst := hndSplit.2.1.1
  have hDisAB : ∀ y ∈ A.map Prod.fst, y ∉ B.map Prod.fst := fun y hy hb => (hndSplit.2.2 y hy).2 y hb rfl
  have hndAB : ((A ++ B).map Prod.fst).Nodup := by
    rw [List.map_append, List.nodup_append]
    exact ⟨hndSplit.1, hndSplit.2.1.2, fun y hy z hz => (hndSplit.2.2 y hy).2 z hz⟩
  let cPrev := A.getLast?.map Prod.fst
  let cNext := B.head?.map Prod.fst
  let h1 := updField h cPrev 3 (optPtr cNext)
  let h2 := updField h1 cNext 2 (optPtr cPrev)
  apply DLL_iff.mpr
  refine ⟨rfl, hndAB, ?_, fun i hi => ?_⟩
  · ext k
    simp only [Finmap.keys_erase, updField_keys, hkeys, Finset.mem_erase,
      List.mem_toFinset, List.map_append, List.map_cons, List.mem_append, List.mem_cons]
    grind
  have hneA : (A ++ B)[i].1 ≠ a := fun e => by
    have hm := List.mem_map.mpr ⟨(A ++ B)[i], List.getElem_mem hi, e⟩
    rw [List.map_append, List.mem_append] at hm
    exact hm.elim haNotA haNotB
  rw [Finmap.lookup_erase_ne hneA]
  by_cases hltA : i < A.length
  · have hiO : i < (A ++ (a, x) :: B).length := by rw [List.length_append]; omega
    have hget : (A ++ B)[i] = A[i] := List.getElem_append_left hltA
    have hgetO : (A ++ (a, x) :: B)[i] = A[i] := List.getElem_append_left hltA
    have hneNext : cNext ≠ some A[i].1 := by
      intro eq
      exact hDisAB _ (List.mem_map_of_mem (List.getElem_mem hltA))
        (List.mem_of_mem_head? (by rw [List.head?_map];exact eq))
    rw [hget, updField_lookup_ne 2 (optPtr cPrev) hneNext]
    have hprevEq : (if _h0 : i = 0 then (none : Option ℕ) else some (A ++ B)[i - 1].1) =
        (if _h0 : i = 0 then none else some (A ++ (a, x) :: B)[i - 1].1) := by
      split_ifs with h0
      · rfl
      · have hlt1 : i - 1 < A.length := by omega
        have hiO1 : i - 1 < (A ++ (a, x) :: B).length := by rw [List.length_append]; omega
        rw [List.getElem_append_left hlt1, List.getElem_append_left hlt1]
    have hlkOrig := hlk i hiO
    rw [hgetO] at hlkOrig
    by_cases hlast : i + 1 = A.length
    · have hAne : A ≠ [] := by intro e; rw [e] at hltA; simp at hltA
      have hcP : cPrev = some A[i].1 := by
        have hgl : A.getLast? = some A[i] := by
          rw [List.getLast?_eq_getLast_of_ne_nil hAne, List.getLast_eq_getElem]; congr 2; omega
        simp [cPrev, hgl]
      have hnxtAB : (A ++ B)[i + 1]?.map Prod.fst = cNext := by
        rw [List.getElem?_append_right (by omega), show i + 1 - A.length = 0 by omega]
        cases B <;> rfl
      change (updField h cPrev 3 (optPtr cNext)).lookup A[i].1 = _
      rw [hcP, updField_lookup_self 3 (optPtr cNext) hlkOrig, hupd1, hnxtAB, hprevEq]
    · have hltS : i + 1 < A.length := by omega
      have hneP : cPrev ≠ some A[i].1 := by
        have hAne : A ≠ [] := by intro e; rw [e] at hltA; simp at hltA
        have hgl : A.getLast? = some A[A.length - 1] := by rw [List.getLast?_eq_getLast_of_ne_nil hAne, List.getLast_eq_getElem]
        simp only [cPrev, hgl, Option.map_some, ne_eq, Option.some.injEq]
        intro eq
        have hij := nodup_getElem_inj hndSplit.1 (i := A.length - 1) (j := i) (by simp; omega) (by simp; omega)
          (by simpa using eq)
        omega
      rw [updField_lookup_ne 3 (optPtr cNext) hneP, hlkOrig, hprevEq]
      have hnxtEq : (A ++ B)[i + 1]?.map Prod.fst = (A ++ (a, x) :: B)[i + 1]?.map Prod.fst := by
        rw [List.getElem?_append_left hltS, List.getElem?_append_left hltS]
      rw [hnxtEq]
  · have hi' : i < A.length + B.length := by simpa [List.length_append] using hi
    let j := i - A.length
    have hj : j < B.length := by omega
    have hiO1 : i + 1 < (A ++ (a, x) :: B).length := by simp; omega
    have hget : (A ++ B)[i] = B[j] := List.getElem_append_right (by omega)
    have hgetO : (A ++ (a, x) :: B)[i + 1] = B[j] := by
      rw [List.getElem_append_right (by omega)]
      have hidx : i + 1 - A.length = j + 1 := by omega
      simp [hidx]
    have hnePrev : cPrev ≠ some B[j].1 := by
      intro eq
      exact hDisAB _ (List.mem_of_mem_getLast? (by rw [List.getLast?_map];exact eq))
        (List.mem_map_of_mem (List.getElem_mem hj))
    have hl1 : h1.lookup B[j].1 = h.lookup B[j].1 := updField_lookup_ne 3 (optPtr cNext) hnePrev
    have hnxtEq : (A ++ B)[i + 1]?.map Prod.fst = (A ++ (a, x) :: B)[i + 2]?.map Prod.fst := by
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
      have h1_ : i + 1 - A.length = j + 1 := by omega
      have h2_ : i + 2 - A.length = j + 2 := by omega
      rw [h1_, h2_]; rfl
    have hlkOrig := hlk (i + 1) hiO1
    rw [hgetO] at hlkOrig
    rw [hget]
    by_cases hj0 : j = 0
    · have hBpos : 0 < B.length := by omega
      have hBhd : B.head? = some B[0] := by cases B with | nil => simp at hBpos | cons _ _ => rfl
      have hcN : cNext = some B[j].1 := by simp [cNext, hBhd, hj0]
      have hprevAB : (if _h0 : i = 0 then (none : Option ℕ) else some (A ++ B)[i - 1].1) = cPrev := by
        have hiA : i = A.length := by omega
        by_cases hA : A = []
        · have hi0 : i = 0 := by simp [hiA, hA]
          simp [hi0, cPrev, hA]
        · have hiPos : i ≠ 0 := by have := List.length_pos_of_ne_nil hA; omega
          simp only [hiPos, ↓reduceDIte, cPrev, List.getLast?_eq_getLast_of_ne_nil hA, Option.map_some, Option.some.injEq]
          rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]
          congr 2; omega
      change (updField h1 cNext 2 (optPtr cPrev)).lookup B[j].1 = _
      rw [hcN, updField_lookup_self 2 (optPtr cPrev) (hl1.trans hlkOrig), hupd2, hnxtEq, hprevAB]
    · have hBpos : 0 < B.length := by omega
      have hBhd : B.head? = some B[0] := by cases B with | nil => simp at hBpos | cons _ _ => rfl
      have hneN : cNext ≠ some B[j].1 := by
        simp only [cNext, hBhd, Option.map_some, ne_eq, Option.some.injEq]
        intro eq
        have hij := nodup_getElem_inj hndSplit.2.1.2 (i := 0) (j := j) (by simp; omega) (by simp; omega)
          (by simpa using eq)
        omega
      rw [updField_lookup_ne 2 (optPtr cPrev) hneN, hl1, hlkOrig, hnxtEq]
      have hiO0 : i < (A ++ (a, x) :: B).length := by simp; omega
      have hprevEq : (if _h0 : i = 0 then (none : Option ℕ) else some (A ++ B)[i - 1].1) =
          (if _h0 : i + 1 = 0 then none else some (A ++ (a, x) :: B)[i + 1 - 1].1) := by
        have hiPos : i ≠ 0 := by omega
        simp only [hiPos, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
        rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have hk : i - A.length = (i - 1 - A.length) + 1 := by omega
        simp only [hk, List.getElem_cons_succ]
      rw [hprevEq]

end DCH.Unified.Merger.TieBookWrapper
