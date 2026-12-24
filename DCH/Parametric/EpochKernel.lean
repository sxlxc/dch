module

public import DCH.Parametric.GlobalQueries
import Mathlib.Tactic

/-! A fixed-epoch arbitrary-time primary/secondary store, independent of
the representation of crossing times. The global doubling loop below
uses only its interface. Operations carry their measured running time. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric
open Kinetic IntervalTree Outer.Catalog Cslib.Algorithms.Lean
open scoped Classical

structure EpochUpdates (S : ℕ→Type) (E : ℕ→ℕ) where
  factor : ℕ
  count : {j : ℕ}→S j→ℕ
  lines : {j : ℕ}→S j→Finset Point
  potential : {j : ℕ}→S j→ℕ
  space : {j : ℕ}→S j→ℕ
  init : (j : ℕ)→TimeM ℕ (S j)
  find : {j : ℕ}→S j→Point→TimeM ℕ Bool
  add : {j : ℕ}→(s : S j)→(p : Point)→256≤j→count s+1≤2^(j+1)→p∉lines s→TimeM ℕ (S j)
  erase : {j : ℕ}→(s : S j)→(p : Point)→256≤j→p∈lines s→TimeM ℕ (S j)
  scan : {j : ℕ}→S j→TimeM ℕ (List Point)
  init_ok : ∀ j,256≤j → count (init j).ret=0 ∧ lines (init j).ret=∅ ∧ (init j).time≤factor*2^j
  empty_bank : ∀ {j} (s : S j),256≤j → count s=0 → potential s≤factor*(2^j*(j+1))
  space_ok : ∀ {j} (s : S j),256≤j → space s≤factor*(count s+2^j+1)
  find_ok : ∀ {j} (s : S j) p,256≤j → ((find s p).ret=true ↔ p∈lines s) ∧ (find s p).time≤factor*(j+1)
  add_ok : ∀ {j} (s : S j) p big cap fresh,
    let z := add s p big cap fresh
    count z.ret=count s+1 ∧ lines z.ret=Insert.insert p (lines s) ∧ z.time+potential z.ret≤potential s+factor*(j+1)
  erase_ok : ∀ {j} (s : S j) p big hit,
    let z := erase s p big hit
    count z.ret=count s ∧ lines z.ret=(lines s).erase p ∧ z.time+potential z.ret≤potential s+factor*((j+1)+(E (j^4))^2)
  scan_ok : ∀ {j} (s : S j),256≤j → (scan s).ret.Nodup ∧ (scan s).ret.toFinset=lines s ∧
    (scan s).ret.length≤count s ∧ (scan s).time≤factor*(count s+1)

structure EpochKernel (S : ℕ→Type) (E : ℕ→ℕ) extends EpochUpdates S E where
  vertical : {j : ℕ}→S j→ℝ→TimeM ℕ (Option Point)
  contact : {j : ℕ}→S j→Point→TimeM ℕ (Option Point)
  vertical_ok : ∀ {j} (s : S j) x,256≤j →
    DirectionalAnswer (lines s) x (vertical s x).ret ∧ (vertical s x).time≤factor*(j+1)
  contact_ok : ∀ {j} (s : S j) p,256≤j →
    ((Envelope.activity (lines s) p).Nonempty → BoundAnswer (lines s) p (contact s p).ret) ∧ (contact s p).time≤factor*(j+1)

namespace EpochUpdates
variable {S : ℕ→Type} {E : ℕ→ℕ}

def loader (K : EpochUpdates S E) (k : ℕ) (big : 256≤k) :
    LocalPhase.Loading (S k) (fun _ => True) (2^(k+1)) (K.factor*(k+1)) True where
  size := K.count
  lines := K.lines
  credit := K.potential
  step s p fresh _ cap := K.add s p big cap fresh
  correct s p fresh _ cap := let z := K.add_ok s p big cap fresh;⟨z.1,z.2.1,fun _ => z.2.2⟩

structure Store (K : EpochUpdates S E) where
  history : ℕ
  exponent : ℕ
  data : S exponent
  level : exponent=epochIndex history
  fits : K.count data≤history

abbrev Store.live {K : EpochUpdates S E} (s : K.Store) := K.lines s.data

theorem Store.large {K : EpochUpdates S E} (s : K.Store) : 256≤s.exponent := s.level ▸ epochIndex_large _
theorem Store.room {K : EpochUpdates S E} (s : K.Store) : s.history<2^(s.exponent+1) := s.level ▸ epochIndex_room _

def Store.empty (K : EpochUpdates S E) : K.Store := ⟨0,256,(K.init 256).ret,rfl,(K.init_ok _ le_rfl).1.le⟩

def rebuild (K : EpochUpdates S E) {j} (s : S j) (big : 256≤j) (n : ℕ) (enough : K.count s≤n) (edge : n=2^(j+1)) :=
  let k := j+1
  let next := K.init k
  let scan := K.scan s
  let h := K.scan_ok s big
  let large := big.trans (Nat.le_succ _)
  let ok := K.init_ok k large
  let all := (K.loader k large).run scan.ret next.ret h.1
    (fun p _ m => Finset.notMem_empty p (ok.2.1 ▸ m))
    (fun _ _ => trivial) (by
      change K.count next.ret+scan.ret.length≤2^(k+1)
      rw [ok.1,Nat.zero_add]
      exact h.2.2.1.trans (enough.trans (edge ▸ Nat.pow_le_pow_right (by decide) (Nat.le_succ _))))
  (⟨all.1.ret,scan.time+next.time+all.1.time+K.space s+3⟩ : TimeM ℕ (S k))

def rebuildFactor (K : EpochUpdates S E) := 64*(K.factor+1)

theorem rebuild_ok (K : EpochUpdates S E) {j} (s : S j) (big : 256≤j) (n : ℕ)
    (enough : K.count s≤n) (edge : n=2^(j+1)) :
    let z := K.rebuild s big n enough edge
    K.count z.ret≤n ∧ K.lines z.ret=K.lines s ∧ z.time+K.potential z.ret≤K.rebuildFactor*growthBank j n := by
  let k := j+1
  let large := big.trans (Nat.le_succ _)
  let xs := K.scan s
  let seed := K.init k
  have h := K.scan_ok s big
  have init := K.init_ok k large
  let all := (K.loader k large).run xs.ret seed.ret h.1 (fun p _ m => Finset.notMem_empty p (init.2.1 ▸ m))
    (fun _ _ => trivial) (by
      change K.count seed.ret+xs.ret.length≤2^(k+1)
      rw [init.1,Nat.zero_add];exact h.2.2.1.trans (enough.trans (edge ▸ Nat.pow_le_pow_right (by decide) (Nat.le_succ _))))
  obtain ⟨cnt,visible,price⟩ := all.2
  change K.count all.1.ret=K.count seed.ret+xs.ret.length at cnt
  change K.lines all.1.ret=xs.ret.toFinset∪K.lines seed.ret at visible
  have work := price trivial
  change all.1.time+K.potential all.1.ret≤K.potential seed.ret+xs.ret.length*(K.factor*(k+1)+1)+1 at work
  have scope : xs.ret.length≤n := h.2.2.1.trans enough
  have start := K.empty_bank seed.ret large init.1
  have space := (K.space_ok s big).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right enough _) _))
  have time := h.2.2.2.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ enough))
  have upper := Nat.mul_le_mul_right (K.factor*(k+1)+1) scope
  have bank := (growth_release big edge).1
  change n*(k+1)+2^j+2^k+1≤8*growthBank j n at bank
  have funds := Nat.mul_le_mul_left (8*(K.factor+1)) bank
  have e : 2^k=n := edge.symm
  have new_ : seed.time≤K.factor*2^k := init.2.2
  rw [e] at new_ start
  refine ⟨cnt.le.trans (by rw [init.1,Nat.zero_add];exact scope),visible.trans (by rw [init.2.1,Finset.union_empty];exact h.2.1),?_⟩
  change xs.time+seed.time+all.1.time+K.space s+3+K.potential all.1.ret≤64*(K.factor+1)*growthBank j n
  change xs.time≤K.factor*(n+1) at time
  change K.potential seed.ret≤K.factor*(n*(k+1)) at start
  nlinarith only [funds,work,time,space,start,new_,upper,Nat.zero_le n,Nat.zero_le (n*k),Nat.zero_le (K.factor*n*k),
    Nat.zero_le (K.factor*n),Nat.zero_le (K.factor*2^j),Nat.zero_le (K.factor*2^k),Nat.zero_le (2^j),Nat.zero_le (2^k),Nat.zero_le K.factor]

end EpochUpdates
end DCH.Parametric
