module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenHitLog
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexProbe
import Mathlib.Tactic

/-! The eight journal entries represent the requests of exactly the removed sites. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Indexing.Old
open PointerMachine DisjointCore
open TieBookWrapper (bit)
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def dropped (zl x w zr : SiteData) (left right : Bool) : List SiteData :=
  (if left then [zl,x] else []) ++ (if right then [w,zr] else [])

private def send (n : ℕ) (a : Triple) := if a.2.1 = .ptr n then [a.1] else []

private theorem hit_send (M : Layout) (z : SiteData) (d : Bool) (n : ℕ) :
    send n (hit M.index z (z.endAt d)) = writes M z d n := by
  cases eq : (z.endAt d).line with
  | none => simp [hit,writes,eq,send,blank]
  | some l =>
    by_cases h : (z.endAt d).kind = .established <;> by_cases k : l.hitB.isSome <;>
      simp [hit,writes,eq,send,blank,h,k]

private theorem entries (index : Loc → ℕ) (zl x w zr : SiteData) (left right : Bool) :
    (List.finRange 8).map (entry (log index zl x w zr left right)) =
      [side index left zl zl.lo,side index left zl zl.hi,side index left x x.lo,side index left x x.hi,
       side index right w w.lo,side index right w w.hi,side index right zr zr.lo,side index right zr zr.hi] := by
  rfl

theorem log_requests (M : Layout) (zl x w zr : SiteData) (left right : Bool) (n : ℕ) :
    let journal := log M.index zl x w zr left right
    (List.finRange 8).flatMap (fun i =>
      if (entry journal i).2.1 = .ptr n then [(entry journal i).1] else []) =
      requests M (dropped zl x w zr left right) n := by
  change ((List.finRange 8).flatMap (send n ∘ entry (log M.index zl x w zr left right))) = _
  have eq : ((List.finRange 8).map (entry (log M.index zl x w zr left right))).flatMap (send n) =
      (List.finRange 8).flatMap (send n ∘ entry (log M.index zl x w zr left right)) := by
    rw [List.flatMap_map]
    rfl
  rw [←eq,entries]
  have low (z : SiteData) : send n (hit M.index z z.lo) = writes M z false n := hit_send M z false n
  have high (z : SiteData) : send n (hit M.index z z.hi) = writes M z true n := hit_send M z true n
  have no : send n blank = [] := rfl
  cases left <;> cases right <;>
    simp [side,dropped,requests,low,high,no]

theorem log_cases (index : Loc → ℕ) (zl x w zr : SiteData) (left right : Bool) (i : Fin 8) :
    let e := entry (log index zl x w zr left right) i
    e = blank ∨ ∃ z ∈ dropped zl x w zr left right, ∃ d, (z.endAt d).kind = .established ∧
      ∃ l ∈ (z.endAt d).line, l.hitB.isSome ∧
        e = (.ptr z.addr,.ptr (l.route.getD (index (l.hitA.getD (z.endAt d).vertex))),bit l.route.isSome) := by
  let e := entry (log index zl x w zr left right) i
  have mem : e ∈ (List.finRange 8).map (entry (log index zl x w zr left right)) :=
    List.mem_map_of_mem (List.mem_finRange i)
  rw [entries] at mem
  by_cases none : e = blank
  · exact .inl none
  have exists_ : ∃ z ∈ dropped zl x w zr left right, ∃ d, e = hit index z (z.endAt d) := by
    cases left <;> cases right <;>
      simp [dropped,side,SiteData.endAt,none,Bool.exists_bool] at mem ⊢ <;> tauto
  obtain ⟨z,m,d,eq⟩ := exists_
  unfold hit at eq
  split at eq
  case isFalse => contradiction
  rename_i est
  cases line : (z.endAt d).line with
  | none => simp [line,none] at eq
  | some l =>
    by_cases k : l.hitB.isSome
    · exact .inr ⟨z,m,d,est,l,line,k,by simpa only [line,ite_eq_left k] using eq⟩
    simp [line,k,none] at eq

end DCH.Unified.Merger.PhysMergerFinal.Finish.Indexing.Old
