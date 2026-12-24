module

public import DCH.JoinDelete.Node
import Mathlib.Tactic

/-! Decomposing the depth potential of §3.2 by nodes. At a node a live
record contributes two units if hidden, one if visible. A marked record
contributes one unit only when visible. Summing along a record's path
gives the two depth formulas in the paper. Four copies pay for merger
work and a separate leaf reserve pays for handling the returned tombstones. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete
open Finset

def liveCount (live : Point → Bool) (L : List Point) : ℤ := (L.filter live).length

def deadCount (live : Point → Bool) (L : List Point) : ℤ := (L.filter fun p => !live p).length

theorem count_partition (live : Point → Bool) (L : List Point) :
    liveCount live L + deadCount live L = L.length := by
  induction L with
  | nil => rfl
  | cons x xs ih => cases h : live x <;> simp [liveCount,deadCount,h] at * <;> omega

private theorem live_append (live : Point → Bool) (A B : List Point) :
    liveCount live (A++B) = liveCount live A + liveCount live B := by simp [liveCount]

private theorem dead_append (live : Point → Bool) (A B : List Point) :
    deadCount live (A++B) = deadCount live A + deadCount live B := by simp [deadCount]

def levelCredit (live : Point → Bool) (S : Finset Point) : ℤ :=
  8*((S.filter fun x => live x = true).card : ℤ) - 4*liveCount live (UpperChain S) +
    4*deadCount live (UpperChain S)

theorem levelCredit_nonneg (live : Point → Bool) (S : Finset Point) : 0 ≤ levelCredit live S := by
  have sub : ((UpperChain S).filter live).toFinset ⊆ S.filter (fun x => live x = true) := by
    intro x hx
    obtain ⟨hv,hl⟩ := List.mem_filter.mp (List.mem_toFinset.mp hx)
    exact mem_filter.mpr ⟨upperVertices_subset _ (mem_upperChain.mp hv),hl⟩
  have nd : ((UpperChain S).filter live).Nodup :=
    ((upperChain_increasing S).imp fun h he => h.ne (congrArg Prod.fst he)).filter _
  have bound := card_le_card sub
  rw [List.toFinset_card_of_nodup nd] at bound
  unfold levelCredit liveCount deadCount
  omega

/-- The exact difference at the parent of a raw deletion, before retiring
the marked records in its newly visible output. -/
theorem levelCredit_remove {S T p live} (del : Removal live S T p)
    (hit : p ∈ UpperChain S) :
    let R := newlyVisible S T
    levelCredit live T + 4*liveCount live R + 4 =
      levelCredit live S + 4*deadCount live R := by
  have eq' : T.filter (fun x => live x = true) = (S.filter (fun x => live x = true)).erase p := by
    ext q
    simp only [mem_filter,mem_erase]
    constructor
    · rintro ⟨hq,hl⟩
      exact ⟨fun e => del.absent (e ▸ hq),del.subset hq,hl⟩
    · rintro ⟨ne,hq,hl⟩
      exact ⟨del.preserve q hq ne (.inl hl),hl⟩
  obtain ⟨A,B,cut⟩ := List.append_of_mem hit
  have new := del.splice cut
  dsimp only
  unfold levelCredit
  rw [eq',new,cut]
  simp only [live_append,dead_append]
  have hp := upperVertices_subset _ (mem_upperChain.mp hit)
  cases status : live p with
  | true =>
    have pos : p ∈ S.filter (fun x => live x = true) := mem_filter.mpr ⟨hp,status⟩
    have h₁ : liveCount live (p::B) = liveCount live B + 1 := by simp [liveCount,status]
    have h₂ : deadCount live (p::B) = deadCount live B := by simp [deadCount,status]
    rw [h₁,h₂]
    have card := card_erase_add_one pos
    omega
  | false =>
    have neg : p ∉ S.filter (fun x => live x = true) := by simp [status]
    have h₁ : liveCount live (p::B) = liveCount live B := by simp [liveCount,status]
    have h₂ : deadCount live (p::B) = deadCount live B + 1 := by simp [deadCount,status]
    rw [erase_eq_of_notMem neg,h₁,h₂]
    ring

def leafCredit (live : Point → Bool) (L : List Point) : ℤ := 2*liveCount live L + 6*deadCount live L

def Node.credit {σ} (live : Point → Bool) : Node σ → ℤ
  | .leaf L => levelCredit live L.toFinset + leafCredit live L
  | .fork a b _ _ => a.credit live + b.credit live + levelCredit live (a.store ∪ b.store)

theorem Node.credit_nonneg {σ} (live : Point → Bool) (t : Node σ) : 0 ≤ t.credit live := by
  induction t with
  | leaf L =>
    simp only [Node.credit,leafCredit]
    have := levelCredit_nonneg live L.toFinset
    have := Int.natCast_nonneg ((L.filter live).length)
    have := Int.natCast_nonneg ((L.filter (fun p => !live p)).length)
    unfold liveCount deadCount
    omega
  | fork a b s loc ha hb =>
    simp only [Node.credit]; have := levelCredit_nonneg live (a.store ∪ b.store); omega

@[simp] theorem forkAt_credit {σ} (live : Point → Bool) (d : Bool) (a b : Node σ) (m loc) :
    (forkAt d a b m loc).credit live = a.credit live + b.credit live + levelCredit live (a.store ∪ b.store) := by
  cases d <;> simp [forkAt,Node.credit,union_comm,add_comm]

/-- At a raw return, each newly visible marked record carries a temporary
debit. Its physical removal during this very flush cancels that debit. -/
def RawCharge {σ} (E : σ → ℤ) (live : Point → Bool) (s t : σ) (L : List Point) :=
  E t + liveCount live L + 5 ≤ E s + 5*deadCount live L

theorem CleanRun.mapStep {σ : Type} {f g : σ → Point → σ → List Point → Prop} {live}
    (map : ∀ s p t L, f s p t L → g s p t L) {s pending acc t out v d k}
    (run : CleanRun f live s pending acc t out v d k) : CleanRun g live s pending acc t out v d k := by
  induction run with
  | nil => exact .nil
  | keep h _ ih => exact .keep h ih
  | drop h del _ _ i j => exact .drop h (map _ _ _ _ del) i j

theorem CleanRun.charge {σ : Type} {step : σ → Point → σ → List Point → Prop}
    {E : σ → ℤ} {live : Point → Bool} {s pending acc t out v d k}
    (hc : ∀ s p t L, step s p t L → live p = false → RawCharge E live s t L)
    (run : CleanRun step live s pending acc t out v d k) :
    E t + out.length - acc.length + 5*deadCount live pending ≤ E s + liveCount live pending := by
  induction run with
  | nil => simp [deadCount,liveCount]
  | keep h _ ih => simp [liveCount,deadCount,h] at *; omega
  | drop h del _ _ ih₁ ih₂ =>
    have ch := hc _ _ _ _ del h
    simp [RawCharge,liveCount,deadCount,h] at *
    omega

end DCH.JoinDelete
