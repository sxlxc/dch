module

public import DCH.Splitter.NearRun
public import DCH.Splitter.FingerCredit
import Mathlib.Tactic

/-! Telescope all suspended tree searches, then combine the last search with
the concrete balanced split. Inclusive duplication at the pivot is charged
explicitly. -/

@[expose] public section
namespace DCH.SplitterTree
open FingerTree ProtectedSearch
variable {ι α : Type*} {t : Links ι α} {L : Layout t}

inductive Pending {c : ProtectedColoring L.n} (initial : State c) :
    {d : ProtectedColoring L.n} → State d → ℕ → ℕ → Prop
  | initial : Pending initial initial 0 0
  | next {before after : ProtectedColoring L.n} {s : State before} {queries steps}
      (prev : Pending initial s queries steps) (hm : before.Shrinks after)
      {new : State after} {cov : ∀ i, ¬ after.Uncolored i}
      (hr : (run (s.shrinks hm)).reply = Reply.pause new cov) :
      Pending initial new (queries+1) (steps+(run (s.shrinks hm)).rounds)

theorem Pending.accounting {c d : ProtectedColoring L.n} {initial : State c} {s : State d}
    {queries steps} (h : Pending initial s queries steps) : initial.moves+steps = s.moves+queries := by
  induction h with
  | initial => rfl
  | @next before after s calls rounds prev hm next cov hr ih =>
    have hc := (run (s.shrinks hm)).contract
    rw [hr] at hc
    simp only [State.shrinks_moves] at hc
    omega

theorem search_total {c d e : ProtectedColoring L.n} {initial : State c} {s : State d}
    {calls steps} (h : Pending initial s calls steps) (hm : d.Shrinks e) {i : ℕ} {ok : e.Uncolored i}
    (found : (run (s.shrinks hm)).reply = Reply.found i ok) :
    steps+(run (s.shrinks hm)).rounds ≤ calls+2*(min i (L.n+1-i)).log2+4 := by
  have ha := h.accounting
  have hc := (run (s.shrinks hm)).contract
  rw [found] at hc
  simp only [State.shrinks_moves,limit] at hc
  omega

/-- Search and balancing share the logarithmic size release. -/
def splitterCredit (n : ℕ) := 6*SplitArray.potential n

theorem complete_split_charge {c d e : ProtectedColoring L.n} {initial : State c} {s : State d}
    {calls steps} (hist : Pending initial s calls steps) (hm : d.Shrinks e)
    {i : ℕ} {ok : e.Uncolored i} (found : (run (s.shrinks hm)).reply = Reply.found i ok)
    {β : Type*} (p : Path β 0) (mark : Marked p) (x : β)
    (rank : i = p.before.length+1) (size : L.n = p.before.length+1+p.after.length) :
    let z := (fingerSplit p mark x).val
    steps + (run (s.shrinks hm)).rounds + z.2.2 + z.1.credit + z.2.1.credit +
      splitterCredit z.1.items.length + splitterCredit z.2.1.items.length ≤
        p.credit+splitterCredit L.n+calls+80 := by
  let a := p.before.length+1
  let b := p.after.length+1
  let z := (fingerSplit p mark x).val
  have hq := search_total hist hm found
  have hs := (fingerSplit p mark x).property
  change z.1.items = p.before++[x] ∧ z.2.1.items = x::p.after ∧ _ at hs
  obtain ⟨hl,hr,ht⟩ := hs
  change z.2.2+z.1.credit+z.2.1.credit ≤ p.credit+15*(min p.before.length p.after.length).log2+35 at ht
  have hsmall : min p.before.length p.after.length ≤ min a b := by dsimp [a,b]; omega
  have hlog := log2_mono_of_le hsmall
  have he : min i (L.n+1-i) = min a b := by rw [rank,size]; dsimp [a,b]; congr 1; omega
  rw [he] at hq
  have sz₁ : z.1.items.length = a := by rw [hl]; simp [a]
  have sz₂ : z.2.1.items.length = b := by rw [hr]; simp [b]
  have sum : a+b = L.n+1 := by dsimp [a,b]; omega
  have hp := SplitArray.split_credit a b
  rw [sum] at hp
  have extra := sizeCredit_extend L.n
  dsimp [sizeCredit] at extra
  change steps+(run (s.shrinks hm)).rounds+z.2.2+z.1.credit+z.2.1.credit+
    splitterCredit z.1.items.length+splitterCredit z.2.1.items.length ≤ _
  rw [sz₁,sz₂]
  dsimp [splitterCredit]
  omega

end DCH.SplitterTree
