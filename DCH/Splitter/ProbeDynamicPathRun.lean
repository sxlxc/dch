module

public import DCH.Splitter.ProbeDynamicPathStep
import Mathlib.Tactic

/-! The physical search stops at any covering pair or detects a gap. Saved states carry no comparison memo table. The preliminary search can use a different pair from the reference search because a gap is resolved by exact replay. -/
@[expose] public section
noncomputable section
namespace DCH.OracleArray.ProbeTree.Junction
open Merger ProtectedSearch TreeSplitter
open scoped Classical

namespace Dynamic
variable {α : Type} {h : ℕ}

variable {n m cap spent : ℕ} {c d : ProtectedColoring n} {row : ℕ → α}
  {s : Finger α} {t : Tape α} {test : α → Bool × Bool}

inductive Walk (t : Tape α) (test : α → Bool × Bool) :
    Finger α → Option (Finger α) → ℕ → Prop
  | split {s : Finger α} (gap : choose t test s.base s.body=.hit) : Walk t test s none 1
  | pause {s : Finger α} (held : choose t test s.base s.body=.stop) : Walk t test s (some s) 1
  | descend {s p : Finger α} {out k} (go : choose t test s.base s.body=.next p)
      (more : Walk t test p out k) : Walk t test s out (k+1)

theorem Resident.cheap (ok : Resident row c cap spent s) : spent≤2*cap+7 := by
  obtain ⟨_,_,_,small,h⟩ := ok
  have := h.cheap
  omega

theorem walk {spent : ℕ} {s : Finger α} (ok : t.Maps n row) (live : Marks n row test c)
    (held : Resident row c cap spent s) (bound : Bound c cap) :
    ∃z k,Walk t test s z k ∧ 0<k ∧ spent+k≤2*cap+8 ∧
      match z with
      | none => ∃i,c.Uncolored i
      | some p => (∀i,¬c.Uncolored i) ∧ Resident row c cap (spent+k-1) p := by
  have fee := held.cheap
  obtain ⟨l,r,k,short,ready⟩ := held
  have sound := step (a:=s.base) (u:=s.body) ok live ready bound short
  cases eq : choose t test s.base s.body with
  | hit =>
    rw [eq,Sound] at sound
    exact ⟨_,_,.split eq,by decide,by omega,sound⟩
  | stop =>
    rw [eq,Sound] at sound
    exact ⟨_,_,.pause eq,by decide,by omega,sound,_,_,_,short,ready⟩
  | next p =>
    rw [eq,Sound] at sound
    obtain ⟨z,j,go,pos,cheap,answer⟩ := walk ok live sound bound
    exact ⟨_,_,.descend eq go,by omega,by omega,by rwa [show spent+(j+1)=spent+1+j by omega]⟩
termination_by 2*cap+8-spent
decreasing_by omega

def NearColor (c : ProtectedColoring n) (m : ℕ) :=
  c.beforeBlue.val≤2^(m+1) ∨ n≤c.redEnd.val+2^(m+1)

theorem limit_rank {j u h : ℕ} (l : 2^h≤j+1) (r : 2^h≤n-u+1)
    (close : j≤2^(m+1) ∨ n≤u+2^(m+1)) : h≤m+2 := by
  by_contra! big
  have exp : 2^(m+1+2)≤(2 : ℕ)^h := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add (2:ℕ) (m+1),show 2^2=(4:ℕ) by decide] at exp
  have pos : 0<2^(m+1) := by positivity
  omega

theorem directions {j u : ℕ} (right : probe c.inspect j=.right)
    (left : probe c.inspect u=.left) :
    j<c.beforeBlue.val ∧ c.redEnd.val<u ∧ j<c.redEnd.val ∧ c.beforeBlue.val<u := by
  simp only [probe,ProtectedColoring.inspect,Prod.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not,
    Bool.and_eq_true] at right left
  split_ifs at right left
  omega

theorem NearColor.bound (near : NearColor c m) : Bound c (m+2) := by
  intro j u h right left l r
  have := directions right left
  unfold NearColor at near
  exact limit_rank l r (by omega)

theorem gap_bound {i : ℕ} (hit : c.Uncolored i)
    (ok : SplitterTree.limit n i≤cap) : Bound c cap := by
  intro j u h right left l r
  have := directions right left
  have := hit.real
  unfold ProtectedColoring.Uncolored at hit
  have small : 2^h≤min i (n+1-i) := by omega
  have := (Nat.le_log2 (by omega : min i (n+1-i)≠0)).mpr small
  unfold SplitterTree.limit at ok
  omega

theorem Resident.resume {st : State c} (ready : Resident row c cap spent s)
    (held : Replay.ValidHistory st) (hm : c.Shrinks d) (limit : st.moves+2≤m) :
    Resident row d m spent s := by
  obtain ⟨lo,hi,h,_,old⟩ := ready
  refine ⟨_,_,_,le_trans ?_ limit,old.shrink hm⟩
  have := held.2.1.near.terminal held.2.2
  have := old.valid.lower
  have := old.valid.upper
  exact limit_rank old.lower old.upper (by omega)

end Dynamic

end DCH.OracleArray.ProbeTree.Junction
