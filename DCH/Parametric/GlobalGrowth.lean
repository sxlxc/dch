module

public import DCH.Parametric.LocalRebuild

/-! Compose actual epochs whenever the historical number of insertions
doubles. Reinsert only survivors, and include both the previous
structure's retirement and the new epoch's initial reserve. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic IntervalTree Cslib.Algorithms.Lean
open scoped Classical
variable {σ : Type} {ops : Merger.Operations σ} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {V : Type} {E : ℕ→ℕ} {hs : Merger.Spec ops rep φ C} {hp : VerticalHeap V E}
  {point : ℕ→Point} {tag : Point→ℕ} {U : Set Point}

def storageFactor (hs : Merger.Spec ops rep φ C) (hp : VerticalHeap V E) :=
  20000*(hp.factor+(Dynamic.OptimalPrimary hs).factor+(BlockState.primary hs).factor+1)

def growthFactor (hs : Merger.Spec ops rep φ C) (hp : VerticalHeap V E) :=
  8*(3*Dynamic.fixedFactor hs hp+3*storageFactor hs hp+5000)

theorem log_capacity (k : ℕ) : logBudget (2^k)≤k+2 := by
  have pos : 1≤(2:ℕ)^k := pow_pos (by decide : 0<(2:ℕ)) _
  have ceil_ := Nat.clog_le_of_le_pow (b:=2) (x:=2^k+1) (y:=k+1) (by rw [pow_succ];omega)
  unfold logBudget; omega

theorem reset_at_boundary {j} (s : LocalPhase hs hp point tag U j) (gen : PairSeparated U) (mon : Monotone E)
    (big : 256≤j) (n : ℕ) (bound : s.count≤n) (edge : n=2^(j+1)) :
    let k := j+1
    let room : n≤2^(k+1) := edge ▸ Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    let z := s.reset gen mon k (big.trans (Nat.le_succ _)) n bound room
    z.ret.count≤n ∧ z.ret.live=s.live ∧ z.time+z.ret.balance≤growthFactor hs hp*growthBank j n := by
  let k := j+1
  let F := Dynamic.fixedFactor hs hp
  let W := storageFactor hs hp
  let cost := 3*F+3*W+5000
  let room : n≤2^(k+1) := edge ▸ Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  let z := s.reset gen mon k (big.trans (Nat.le_succ _)) n bound room
  obtain ⟨cnt,live,work⟩ := s.reset_ok gen mon k big (big.trans (Nat.le_succ _)) n bound room
  have len := s.surviving
  have limit : s.live.card≤n := (congrArg Finset.card len.2.1).symm.le.trans ((List.toFinset_card_le _).trans (len.2.2.trans bound))
  have spend := growth_release big edge
  have log : logBudget n≤k+2 := edge ▸ log_capacity _
  have localCharge := Nat.mul_le_mul bound (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 2 log) (F*k)) 15)
  have space := Nat.mul_le_mul_left W (Nat.add_le_add_right (Nat.add_le_add_right bound (2^j)) 1)
  have released := Nat.mul_le_mul_left cost spend.1
  change z.time+z.ret.balance≤ F*(2^k*k)+s.count*(F*k+2*logBudget n+15)+W*(s.count+2^j+1)+2000*2^k+10 at work
  have fk : 2^k=n := edge.symm
  rw [fk] at work
  change cost*(n*(k+1)+2^j+2^k+1)≤cost*(8*growthBank j n) at released
  rw [fk] at released
  refine ⟨cnt.le.trans limit,live,?_⟩
  change z.time+z.ret.balance≤8*cost*growthBank j n
  dsimp only [cost] at released ⊢
  nlinarith only [released,work,localCharge,space,Nat.zero_le (F*n*k),Nat.zero_le (F*n),Nat.zero_le (F*2^j),
    Nat.zero_le (W*n*k),Nat.zero_le (W*n),Nat.zero_le (W*2^j),Nat.zero_le (n*k),Nat.zero_le (2^j),Nat.zero_le n,Nat.zero_le W,Nat.zero_le F]

structure Historical (hs : Merger.Spec ops rep φ C) (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ) (U : Set Point) where
  history : ℕ
  exponent : ℕ
  phase : LocalPhase hs hp point tag U exponent
  exponent_eq : exponent=epochIndex history
  bound : phase.count≤history

namespace Historical

def empty (hs : Merger.Spec ops rep φ C) (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ) (U : Set Point) :
    Historical hs hp point tag U := ⟨0,256,LocalPhase.empty hs hp point tag U 256,rfl,le_rfl⟩

abbrev live (s : Historical hs hp point tag U) := s.phase.live
theorem large (s : Historical hs hp point tag U) : 256≤s.exponent := s.exponent_eq ▸ epochIndex_large _
theorem room (s : Historical hs hp point tag U) : s.history<2^(s.exponent+1) := s.exponent_eq ▸ epochIndex_room _

def escrow (s : Historical hs hp point tag U) := s.phase.balance+growthFactor hs hp*growthBank s.exponent s.history

def credit (s : Historical hs hp point tag U) := if s.history=0 then 0 else s.escrow

def finishAny (s : Historical hs hp point tag U)
    (v : LocalPhase hs hp point tag U s.exponent) (count : v.count=s.phase.count+1) :
    TimeM ℕ (Historical hs hp point tag U) :=
  let n := s.history+1
  let bound : v.count≤n := count ▸ Nat.succ_le_succ s.bound
  if edge : n=2^(s.exponent+1) then
    let k := s.exponent+1
    let room : n≤2^(k+1) := edge ▸ Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    let z := v.resetAny k (s.large.trans (Nat.le_succ _)) n bound room
    have shape := v.resetAny_shape k (s.large.trans (Nat.le_succ _)) n bound room
    have total : v.live.card≤n := (congrArg Finset.card v.surviving.2.1).symm.le.trans
      ((List.toFinset_card_le _).trans (v.surviving.2.2.trans bound))
    ⟨⟨n,k,z.ret,(index_at_boundary s.large edge).symm,shape.1.le.trans total⟩,z.time+1⟩
  else
    ⟨⟨n,s.exponent,v,by
      rcases epochIndex_step s.history with same|⟨hit,_⟩
      · exact s.exponent_eq.trans same.symm
      · exact (edge (s.exponent_eq ▸ hit)).elim,bound⟩,1⟩

abbrev finish (s : Historical hs hp point tag U) (_gen : PairSeparated U) (_mon : Monotone E)
    (v : LocalPhase hs hp point tag U s.exponent) (count : v.count=s.phase.count+1) := s.finishAny v count

theorem finishAny_shape (s : Historical hs hp point tag U) (v : LocalPhase hs hp point tag U s.exponent)
    (count : v.count=s.phase.count+1) :
    let z := s.finishAny v count
    z.ret.history=s.history+1 ∧ z.ret.live=v.live := by
  unfold finishAny;dsimp only;split
  next edge =>
    let bound : v.count≤s.history+1 := count ▸ Nat.succ_le_succ s.bound
    let room : s.history+1≤2^(s.exponent+1+1) := edge ▸ Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    exact ⟨rfl,(v.resetAny_shape (s.exponent+1) (s.large.trans (Nat.le_succ _)) (s.history+1) bound room).2⟩
  next _ => exact ⟨rfl,rfl⟩

theorem finish_ok (s : Historical hs hp point tag U) (gen : PairSeparated U) (mon : Monotone E)
    (v : LocalPhase hs hp point tag U s.exponent) (count : v.count=s.phase.count+1) :
    let z := s.finish gen mon v count
    z.ret.history=s.history+1 ∧ z.ret.live=v.live ∧
      z.time+z.ret.credit≤v.balance+growthFactor hs hp*growthBank s.exponent (s.history+1)+1 := by
  unfold finish finishAny; dsimp only; split
  next edge =>
    let big := s.large.trans (Nat.le_succ _)
    let n := s.history+1
    let k := s.exponent+1
    let bound : v.count≤n := count ▸ Nat.succ_le_succ s.bound
    let room : n≤2^(k+1) := (show n=2^k from edge).le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    let z := v.reset gen mon k big n bound room
    obtain ⟨_,live,paid⟩ := reset_at_boundary v gen mon s.large n bound edge
    have zero := (growth_release s.large edge).2
    refine ⟨rfl,live,?_⟩
    change z.time+1+(if n=0 then 0 else z.ret.balance+growthFactor hs hp*growthBank k n)≤_
    change growthBank k n=0 at zero
    rw [ite_eq_right (Nat.succ_ne_zero _),zero,Nat.mul_zero,Nat.add_zero]
    change z.time+z.ret.balance≤growthFactor hs hp*growthBank s.exponent (s.history+1) at paid
    omega
  next => exact ⟨rfl,rfl,by simp only [credit,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,ite_false,escrow];omega⟩

end Historical
end DCH.Parametric.Outer.Catalog
