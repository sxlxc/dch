module

public import DCH.Kinetic.Incremental

/-! An expired right-active line pays for a logarithmic search in the
insertion-only base heap. The prefix-sum potential handles changes of
logarithmic budget at powers of two. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic

open Rebuild Envelope
open Classical

def futureLines (S : Finset Point) (t : ℝ) :=
  S.filter (fun p => ∃ v ≥ t, RightActive S p v)

theorem future_antitone (S : Finset Point) {t u} (hu : t ≤ u) : futureLines S u ⊆ futureLines S t := by
  intro p hp
  obtain ⟨hp,v,huv,active⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hp,v,hu.trans huv,active⟩

theorem expired_spends {S t u} (a : RightAnswer S t) (later : t ≤ u) (past : a.expires ≤ ↑u) :
    (futureLines S u).card < (futureLines S t).card := by
  apply Finset.card_lt_card <| (Finset.ssubset_iff_of_subset (future_antitone S later)).mpr ?_
  refine ⟨a.line,Finset.mem_filter.mpr ⟨a.stored,t,le_rfl,a.rightActive⟩,?_⟩
  intro mem; obtain ⟨_,v,huv,_,w,hvw,hw⟩ := Finset.mem_filter.mp mem
  have le := (a.future w (later.trans (huv.trans hvw.le))).1 hw
  exact ((huv.trans_lt hvw).not_ge (WithTop.coe_le_coe.mp (le.trans past)))

theorem future_insert (S : Finset Point) (a : Point) (t : ℝ) :
    futureLines (insert a S) t ⊆ insert a (futureLines S t) := by
  intro p hp; obtain ⟨mem,v,hv,atV,w,hw,atW⟩ := Finset.mem_filter.mp hp
  rcases Finset.mem_insert.mp mem with eq|prev
  · exact Finset.mem_insert.mpr (.inl eq)
  · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨prev,v,hv,
      activity_antitone (Finset.subset_insert ..) p atV,w,hw,activity_antitone (Finset.subset_insert ..) p atW⟩)

def baseUnits (S : Finset Point) : Option ℝ → ℕ
  | none => if S = ∅ then 0 else S.card+1
  | some t => (futureLines S t).card

theorem units_bound (S : Finset Point) (t : Option ℝ) : baseUnits S t ≤ S.card+1 := by
  cases t with
  | none => simp [baseUnits]; split <;> omega
  | some t => exact (Finset.card_le_card (show futureLines S t ⊆ S from Finset.filter_subset ..)).trans (Nat.le_succ _)

theorem units_insert (S : Finset Point) (a : Point) (t : Option ℝ) : baseUnits (insert a S) t ≤ baseUnits S t+2 := by
  have h := Finset.card_insert_le a S
  cases t with
  | none => by_cases e : S = ∅ <;> simp [baseUnits,e]; omega
  | some t =>
    have h := (Finset.card_le_card (future_insert S a t)).trans (Finset.card_insert_le ..)
    change (futureLines (insert a S) t).card ≤ (futureLines S t).card+2; omega

def searchBank (n f : ℕ) := bank (n+f) - bank n

theorem searchBank_spend {n f g} (spend : g < f) :
    logBudget n + searchBank n g ≤ searchBank n f := by
  have h := bank_mono (show n ≤ n+g by omega)
  have grow := bank_mono (show n+g+1 ≤ n+f by omega)
  rw [bank] at grow
  have l := logBudget_mono (show n ≤ n+g+1 by omega)
  unfold searchBank; omega

theorem searchBank_mono (n : ℕ) {f g} (le : f ≤ g) : searchBank n f ≤ searchBank n g :=
  Nat.sub_le_sub_right (bank_mono (Nat.add_le_add_left le n)) _

theorem searchBank_insert (n f g : ℕ) (fit : f ≤ n+1) (next : g ≤ f+2) :
    searchBank (n+1) g ≤ searchBank n f + 9*logBudget (n+1) := by
  have mo := bank_mono (show n+1+g ≤ (n+f)+3 by omega)
  have before := bank_mono (show n ≤ n+f by omega)
  have one := logBudget_twice (n := n+1) (m := n+f+2) (by omega)
  have two := logBudget_twice (n := n+f+2) (m := n+f+3) (by omega)
  have prev := logBudget_mono (show n+f+1 ≤ n+f+2 by omega)
  have pos : 1 ≤ logBudget (n+1) := Nat.le_add_right 1 _
  unfold searchBank
  simp only [bank] at mo ⊢
  change logBudget (n+f+1+1) ≤ logBudget (n+1)+1 at one
  change logBudget (n+f+2+1) ≤ logBudget (n+f+1+1)+1 at two
  change logBudget (n+f+1) ≤ logBudget (n+f+1+1) at prev
  omega

theorem searchBank_cap (n f : ℕ) (fit : f ≤ n+1) :
    searchBank n f ≤ (n+1)*(logBudget n+1) := by
  have rate := logBudget_twice (n := n) (m := n+f) (by omega)
  have bound (g : ℕ) : bank (n+g) ≤ bank n + g*logBudget (n+g) := by
    induction g with
    | zero => simp
    | succ g ih =>
      have up := Nat.mul_le_mul_left g (logBudget_mono (show n+g ≤ n+g+1 by omega))
      rw [show n+(g+1) = n+g+1 from rfl,bank,Nat.succ_mul]; omega
  exact (Nat.sub_le_iff_le_add.mpr (by simpa [Nat.add_comm] using bound f)).trans (Nat.mul_le_mul fit rate)

end DCH.Kinetic
