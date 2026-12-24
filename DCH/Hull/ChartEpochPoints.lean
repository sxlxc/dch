module

public import DCH.Hull.ChartEpochReset
import Mathlib.Tactic

/-! The remaining point routines need only maintain their own saved
state, the query index, and four header fields. No history argument,
retirement outputs, or code for epoch transitions is required. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch
open PointerMachine HeapFrame Parametric
open scoped Classical

variable {K : ℕ} {S : ℕ → Type} {E : ℕ → ℕ} {U : EpochUpdates S E}

structure PointProgram (S : ℕ → Type) (K : ℕ) where
  root : Fin K
  header : Header K
  root_ne : root≠header.level
  live_ne : header.live≠header.level
  points_ne : header.points≠header.level
  arena_ne : header.arena≠header.level
  add : Routine (9+K) 6
  erase : Routine (9+K) 6
  privateState : {j : ℕ} → S j → ℕ → Store K 6 → Prop
  multiplier : ℕ
  slack : ℕ
  cells : ℕ

def PointProgram.program (P : PointProgram S K) (U : EpochUpdates S E) : Stages S K where
  root := P.root
  add := P.add
  erase := .seq (port 0) P.erase (P.header.heads.code (port 0))
  rebuild := P.header.prepare
  privateState := fun {j} a cr m => P.privateState a cr m ∧
    P.header.Stored j (U.scan a).ret m
  multiplier := P.multiplier
  slack := P.slack+4
  load := 2*K+20
  cells := P.cells

structure Points (U : EpochUpdates S E) (A : View S) (P : PointProgram S K) : Prop where
  initial : P.privateState (U.init 256).ret 0 ⟨fun _ => .nil,∅⟩
  empty : ∀ {j}, 256≤j →
    P.privateState (U.init (j+1)).ret 0 ⟨P.header.emptyRegs (j+1),∅⟩
  size : ∀ {j} {a : S j} {cr m}, 256≤j → U.count a≤2^(j+1) →
    Ready A (P.program U) a cr m → m.size≤(P.program U).room j
  insert : ∀ {j} {a : S j} {cr} (s : Memory K 6) {owned frame : Rows 6},
    s.heap=owned ∪ frame → owned.Disjoint frame → Ready A (P.program U) a cr ⟨s.extra,owned⟩ →
    ∀ p big room fresh, Argument s p →
    (P.program U).Call A P.add j cr s frame (U.add a p big room fresh) (P.slack*(j+1))
      (fun _ _ => True)
  remove : ∀ {j} {a : S j} {cr} (s : Memory K 6) {owned frame : Rows 6},
    s.heap=owned ∪ frame → owned.Disjoint frame → Ready A (P.program U) a cr ⟨s.extra,owned⟩ →
    U.count a<2^(j+1) → ∀ p big live, Argument s p →
    (P.program U).Call A P.erase j cr s frame (U.erase a p big live) (P.slack*(j+1))
      (fun _ _ => True)

namespace Points
variable {A : View S} {P : PointProgram S K}

theorem empty_scan (U : EpochUpdates S E) {j : ℕ} (big : 256≤j) :
    (U.scan (U.init j).ret).ret=[] := by
  have fit := (U.scan_ok (U.init j).ret big).2.2.1
  rw [(U.init_ok j big).1] at fit
  exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero fit)

theorem start (ok : Points U A P) :
    (P.program U).privateState (U.init 256).ret 0 ⟨fun _ => .nil,∅⟩ := by
  refine ⟨ok.initial,?_⟩
  rw [empty_scan U le_rfl]
  exact ⟨.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩,rfl,[],trivial,List.nodup_nil,by simp,rfl⟩

theorem blank (ok : Points U A P) {j : ℕ} (big : 256≤j)
    (layer : A (U.init (j+1)).ret ∅ .nil) :
    Ready A (P.program U) (U.init (j+1)).ret 0 ⟨P.header.emptyRegs (j+1),∅⟩ := by
  have empty : Arena.project (F:=4) ∅ = ∅ := by
    apply Finmap.ext_lookup
    intro i
    simp
  have root : P.header.emptyRegs (j+1) (P.program U).root=.nil :=
    Function.update_of_ne P.root_ne ..
  refine ⟨⟨ok.empty big,?_⟩,?_,?_⟩
  · rw [empty_scan U (big.trans (Nat.le_succ _))]
    refine ⟨.inr ?_,.inl ⟨rfl,?_⟩,?_,[],trivial,List.nodup_nil,by simp,?_⟩
    all_goals simp [Header.emptyRegs,Entries,P.live_ne,P.points_ne,P.arena_ne]
  · change Closed (Arena.project ∅) (P.header.emptyRegs (j+1) (P.program U).root)
    rw [empty,root]
    exact Closed.empty
  · change A _ (Arena.project ∅) (P.header.emptyRegs (j+1) (P.program U).root)
    rw [empty,root]
    exact layer

end Points
end DCH.Primal.Physical.ChartIndex.Growth.Epoch
