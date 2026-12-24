module

public import DCH.Kinetic.BlockStore
public import DCH.Kinetic.ThreadRead

/-! A primary implementation from the paper's public merger interface.
Its normal calls run the checked Join--Delete operations, both indexes,
and a private arena. Seek obtains a physical address from the ordered
index, and follow performs a single read at that address. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic.BlockState

open Merger JoinDelete Cslib.Algorithms.Lean Finset Tournament

def located {σ rep} (s : Store (σ := σ) rep) (t : ℝ) : TimeM ℕ (Option (Threaded.Tag × WithTop ℝ)) :=
  match s.block with
  | none => ⟨none,1⟩
  | some b => Threaded.seek (s := b.threads) b.index t

def observed {σ rep} (s : Store (σ := σ) rep) (p : Point) :=
  s.block.bind (fun b => Threaded.observe b.threads p)

def resident {σ rep} (s : Store (σ := σ) rep) (x : Threaded.Tag) := ∃ b ∈ s.block, Threaded.Stored b.threads x

def follow {σ rep} (s : Store (σ := σ) rep) (a : Threaded.Tag) : TimeM ℕ (Option Threaded.Tag) :=
  ⟨s.block.bind (fun b => Threaded.read b.threads a),1⟩

def publicSeek {σ rep} (s : Store (σ := σ) rep) (t : ℝ) : TimeM ℕ (Option Record) :=
  let z := located s t
  ⟨z.ret.map Threaded.payload,z.time⟩

theorem located_spec {σ rep} (s : Store (σ := σ) rep) (t : ℝ) (C : ℕ) :
    SeekOK s.lines t (publicSeek s t).ret ∧
    (∀ z ∈ (located s t).ret, resident s z.1) ∧
    (publicSeek s t).time ≤ budget C * logBudget s.weight := by
  have lg : 1 ≤ logBudget s.weight := Nat.le_add_right ..
  have pay : 6*logBudget s.weight ≤ budget C*logBudget s.weight :=
    Nat.mul_le_mul_right _ (by unfold budget; omega)
  cases h : s.block with
  | none =>
    refine ⟨⟨by simp [Store.lines,h,publicSeek,located],by simp [publicSeek,located,h]⟩,
      by simp [located,h],?_⟩
    simp [publicSeek,located,h]; omega
  | some b =>
    obtain ⟨eq,good,cost⟩ := Threaded.seek_ok b.threaded b.indexed t
    have small := b.fit.trans (s.cap b (by simp [h]))
    have lg' := ChainTree.log2_mono (Nat.add_le_add_right small 1)
    have ceil := Nat.log_le_clog 2 (s.weight+1)
    rw [←Nat.log2_eq_log_two] at ceil
    refine ⟨?_,?_,?_⟩
    · simpa [Store.lines,h,publicSeek,located,eq,Core.lines] using (ChainTree.seek_ok b.indexed t).1
    · intro z hz
      exact ⟨b,by simp [h],good z (by simpa [located,h] using hz)⟩
    · simp only [publicSeek,located,h]
      change (Threaded.seek (s := b.threads) b.index t).time ≤ 6*(b.lines.card+1).log2+6 at cost
      unfold logBudget at pay ⊢
      omega

def primary {σ ops rep φ C} (hs : Spec (σ := σ) ops rep φ C) : Primary (Store rep) where
  lines := Store.lines
  weight := Store.weight
  bank := Store.bank φ C
  empty := vacant rep 0
  singleton := leaf rep
  join a b := (joinCall hs a b).val
  erase a p := (eraseCall hs a p).val
  seek := publicSeek
  previous := observed
  Location := Threaded.Tag
  point := Threaded.Tag.point
  name := Threaded.Tag.name
  restore := Threaded.Tag.mk
  restore_name _ := rfl
  resident := resident
  seekLocated := located
  follow := follow
  factor := budget C
  fit := Store.fit
  empty_set := rfl
  empty_weight := rfl
  empty_bank := rfl
  leaf_set p := by simp [Store.lines,leaf,singleton,Core.lines,CleanBlock.remaining,CleanBlock.allLive,Node.store]
  leaf_weight _ := rfl
  leaf_cost p := by
    change 32 + ((singleton rep p).funds φ C).toNat ≤ budget C
    rw [singleton_funds]
    simp [budget]
    omega
  join_set a b := (joinCall hs a b).property.set_eq
  join_weight a b := (joinCall hs a b).property.weight
  join_cost a b := (joinCall hs a b).property.work
  erase_set a p := (eraseCall hs a p).property.set_eq
  erase_weight a p _ := (eraseCall hs a p).property.weight
  erase_cost a p := (eraseCall hs a p).property.work
  seek_ok s t := (located_spec s t C).1
  seek_cost s t := (located_spec s t C).2.2
  seek_location _ _ := rfl
  seek_resident s t := (located_spec s t C).2.1
  seek_ticks _ _ := le_rfl
  previous_ok s p member := by
    cases h : s.block with
    | none =>
      have bad := upperVertices_subset _ member
      simp [Store.lines,h] at bad
    | some b =>
      have active : p ∈ upperVertices b.lines := by simpa [Store.lines,h] using member
      have seen := Threaded.observe_ok b.threaded p active
      have val : observed s p = Threaded.observe b.threads p := by simp [observed,h]
      rw [val]
      cases e : Threaded.observe b.threads p <;> simpa [e,Store.lines,h,Core.lines] using seen
  follow_value s a ok := by
    obtain ⟨b,mem,stored⟩ := ok
    have h : s.block = some b := mem
    simpa [follow,observed,h] using (Threaded.observe_at b.threaded a stored).symm
  follow_resident s a ok z hz := by
    obtain ⟨b,mem,stored⟩ := ok
    have h : s.block = some b := mem
    have got : Threaded.read b.threads a = some z := by simpa [follow,h] using hz
    have valid := Threaded.read_ok b.threaded a stored
    exact ⟨b,mem,(by simpa only [got] using valid : Threaded.Stored b.threads z ∧ _).1⟩
  follow_ticks _ _ _ := le_rfl
  space := Store.space ops
  space_ok := Store.space_ok hs

end DCH.Kinetic.BlockState
