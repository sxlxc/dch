module

public import DCH.Hull.ChartEpochStages
public import DCH.Hull.ChartGrowthStart
import Mathlib.Tactic

/-! Split off the initial scan of a growing epoch. In this interface
the rebuild entry is used only to expose the old data and initialize
the next empty level. The replay loop and old heap sweep are supplied
by the caller. The scan order matches the functional loader exactly. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch
open PointerMachine HeapFrame Parametric Kinetic Cslib.Algorithms.Lean
open scoped Classical

variable {K : ℕ} {S : ℕ → Type} {E : ℕ → ℕ}

structure Seed (U : EpochUpdates S E) (A : View S) (P : Stages S K) : Prop where
  initial : P.privateState (U.init 256).ret 0 ⟨fun _ => .nil,∅⟩
  size : ∀ {j} {a : S j} {cr m}, 256≤j → U.count a≤2^(j+1) →
    Ready A P a cr m → m.size≤P.room j
  insert : ∀ {j} {a : S j} {cr} (s : Memory K 6) {owned frame : Rows 6},
    s.heap=owned ∪ frame → owned.Disjoint frame → Ready A P a cr ⟨s.extra,owned⟩ →
    ∀ p big room fresh, Argument s p →
    P.Call A P.add j cr s frame (U.add a p big room fresh) (P.slack*(j+1))
      (fun _ _ => True)
  remove : ∀ {j} {a : S j} {cr} (s : Memory K 6) {owned frame : Rows 6},
    s.heap=owned ∪ frame → owned.Disjoint frame → Ready A P a cr ⟨s.extra,owned⟩ →
    ∀ n, U.count a≤n → n<2^(j+1) → ∀ p big live, Argument s p →
    P.Call A P.erase j cr s frame (U.erase a p big live) (P.slack*(j+1))
      (fun h t => 2*((U.lines a).erase p).card≤n → Retire h t ((U.lines a).erase p))
  prepare : ∀ {j} {a : S j} {cr} (s : Memory K 6) {owned frame : Rows 6},
    s.heap=owned ∪ frame → owned.Disjoint frame → Ready A P a cr ⟨s.extra,owned⟩ →
    256≤j → U.count a≤2^(j+1) →
    ∃ t seed old x work, P.rebuild.Runs s t work (P.room j+frame.keys.card) ∧
      t.heap=seed ∪ (old ∪ frame) ∧ seed.Disjoint (old ∪ frame) ∧ old.Disjoint frame ∧
      old.keys.card≤P.room j ∧ Ready A P (U.init (j+1)).ret x ⟨t.extra,seed⟩ ∧
      work+x ≤ cr+P.multiplier*((U.scan a).time+(U.init (j+1)).time)+P.load*loadSize j ∧
      Entries old (t.reg (port 5)) (U.scan a).ret ∧
      t.reg (port 3)=.scalar (U.scan a).ret.length ∧
      ∃ xs, Arena.SpineAt (F:=4) 5 old xs ∧ xs.Nodup ∧ xs.toFinset=old.keys ∧
        t.reg (port 6)=Arena.front xs .nil

namespace Stages

variable (P : Stages S K)

def body : Code K := .seq (io 0) (read.code (io 0)) (P.add.bank 4)

def replay : Code K := .repeatWhile more (aux 3) P.body

def reload : Code K := .seq (io 0) (P.rebuild.bank 4)
  (.seq (io 0) (remember.code (io 0)) (.seq (io 0) P.replay (dispose K)))

def assembled : Stages S (K+4) where
  root := Fin.castAdd 4 P.root
  add := P.add.bank 4
  erase := P.erase.bank 4
  rebuild := P.reload
  privateState a cr m := P.privateState a cr m.base
  multiplier := P.multiplier
  slack := P.slack
  load := P.load+P.slack+4*P.cells+40
  cells := 3*P.cells

theorem assembled_ready {A : View S} {j} (a : S j) (cr : ℕ) (m : Store (K+4) 6) :
    Ready A P.assembled a cr m ↔ Ready A P a cr m.base :=
  ⟨fun r => ⟨r.private_,r.closed,r.query⟩,fun r => ⟨r.private_,r.closed,r.query⟩⟩

theorem assembled_room (j : ℕ) : P.room j≤P.assembled.room j :=
  Nat.mul_le_mul_right _ (show P.cells≤3*P.cells by omega)

end Stages
end DCH.Primal.Physical.ChartIndex.Growth.Epoch
