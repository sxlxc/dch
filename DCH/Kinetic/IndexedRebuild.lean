module

public import DCH.Kinetic.IndexedOps

/-! Carry the real-key dictionary and all public handles across an epoch
transition. The new local history counts exactly the reinserted live lines.
Include retirement of the old stores and initialization of the empty slot trees
in the rebuild charge. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic

open Cslib.Algorithms.Lean

def setupCost (j : ℕ) := 20*(2^(epochHeight j)*(epochHeight j+1))+1

def Indexed.rebuildAt {K H D j t} {A : Instance H D} (P : Primary K) (s : Indexed K H A j t) (k : ℕ)
    (u : ℝ) : TimeM ℕ (Option (Indexed K H A k u)) :=
  let load := rebuild P A k u s.issued s.store.read
  let z := load.ret.map fun v => ⟨v,s.index,s.issued,s.history,v.state.directory.fresh⟩
  ⟨z,load.time+epochStorage P s.store.state+s.history+setupCost k+2⟩

theorem Indexed.rebuildAt_ok {K H D j t} {A : Instance H D} (P : Primary K) (s : Indexed K H A j t)
    (ok : s.OK P) (large : 256 ≤ j) (k : ℕ) (big : 256 ≤ k) (u : ℝ) (room : s.history ≤ 2^(k+1)) :
    let out := s.rebuildAt P k u
    ∃ v, out.ret = some v ∧ v.OK P ∧ v.history = s.history ∧ v.store.state.layer.live P = s.store.state.layer.live P ∧
      out.time + v.store.state.credit P ≤ (8000*(A.factor+P.factor+1))*
        (s.history*(k+1)+2^j+2^k+1) := by
  let S := s.store.state.layer.live P
  have total := s.survivors_le P ok
  have present (i a) (h : s.store.read i = some a) : i ∈ s.issued := by
    cases get : s.store.location i with
    | none => simp [Loaded.read,get] at h
    | some n => exact (ok.allocated i n get).1
  have inject (i m a) (p : s.store.read i = some a) (q : s.store.read m = some a) : i = m :=
    Option.some.inj ((ok.named i a p).symm.trans (ok.named m a q))
  obtain ⟨z,run,zok,live,read,fresh,allocated,cost⟩ := rebuild_ok P A u s.issued s.store.read S ok.distinct
    present inject ok.visible big (total.trans room)
  let v : Indexed K H A k u := ⟨z,s.index,s.issued,s.history,z.state.directory.fresh⟩
  have zn : v.localCount = S.card := fresh
  refine ⟨v,by simp [Indexed.rebuildAt,run,v],?_,rfl,live,?_⟩
  · refine ⟨zn ▸ zok,zn ▸ total,ok.distinct,ok.length,ok.earlier,ok.size,allocated,?_,?_⟩
    · intro i a h; exact ok.named i a (congrFun read i ▸ h)
    · intro p; change p ∈ z.state.layer.live P ↔ ∃ i, z.read i = some p
      rw [live,read]; exact ok.visible p
  · let F := A.factor+P.factor+1
    have stale := epoch_storage_bound P s.store.state ok.epoch large
    have seed := (epoch_storage big).2
    have retired := Nat.mul_le_mul_left (2000*F) (Nat.add_le_add_right (Nat.add_le_add_right ok.bound (2^j)) 1)
    have reloaded := Nat.mul_le_mul_right (3000*F*k+2) total
    change S.card ≤ s.history at total
    change S.card*(3000*F*k+2) ≤ _ at reloaded
    change epochStorage P s.store.state ≤ 2000*F*(s.localCount+2^j+1) at stale
    have one : 1 ≤ F := Nat.le_add_left 1 _
    have costSeed := Nat.mul_le_mul_right (2^k) one
    have costN := Nat.mul_le_mul_right s.history one
    rw [ok.length] at cost
    change (rebuild P A k u s.issued s.store.read).time + epochStorage P s.store.state + s.history + setupCost k+2 +
      z.state.credit P ≤ 8000*F*(s.history*(k+1)+2^j+2^k+1)
    change (rebuild P A k u s.issued s.store.read).time + z.state.credit P ≤
      5*s.history+S.card*(3000*F*k+2)+2 at cost
    unfold setupCost
    nlinarith [Nat.zero_le (F*s.history*k), Nat.zero_le (F*2^j), Nat.zero_le (F*2^k), Nat.zero_le (F*s.history)]

end DCH.Kinetic
