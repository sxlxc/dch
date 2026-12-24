module

public import DCH.Parametric.EpochKernel

/-! Growth, purge, and one-step amortization for a fixed-epoch heap
using arbitrary internal comparisons. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.EpochUpdates
open Kinetic IntervalTree Outer.Catalog Cslib.Algorithms.Lean
open scoped Classical
variable {S : ℕ→Type} {E : ℕ→ℕ} {K : EpochUpdates S E}

def Store.credit (s : K.Store) := if s.history=0 then 0 else K.potential s.data+K.rebuildFactor*growthBank s.exponent s.history

def startup (K : EpochUpdates S E) := K.factor*(2^256*257)

theorem Store.cover (s : K.Store) : K.potential s.data+K.rebuildFactor*growthBank s.exponent s.history≤s.credit+K.startup := by
  by_cases zero : s.history=0
  · have j : s.exponent=256 := s.level.trans (zero ▸ rfl)
    have n : K.count s.data=0 := Nat.eq_zero_of_le_zero (s.fits.trans zero.le)
    have credit := K.empty_bank s.data s.large n
    have limit : 2^s.exponent*(s.exponent+1)=2^256*257 := by rw [j]
    rw [limit] at credit
    simpa only [Store.credit,zero,ite_true,growthBank,Nat.zero_sub,Nat.zero_mul,Nat.mul_zero,Nat.add_zero,Nat.zero_add,startup] using credit
  · simp [Store.credit,zero]

def finish (s : K.Store) (v : S s.exponent) (asc : K.count v=K.count s.data+1) : TimeM ℕ K.Store :=
  let n := s.history+1
  let good : K.count v≤n := asc ▸ Nat.succ_le_succ s.fits
  if edge : n=2^(s.exponent+1) then
    let built := K.rebuild v s.large n good edge
    let ok := K.rebuild_ok v s.large n good edge
    ⟨⟨n,s.exponent+1,built.ret,(index_at_boundary s.large edge).symm,ok.1⟩,built.time+1⟩
  else
    ⟨⟨n,s.exponent,v,by
      rcases epochIndex_step s.history with eq|⟨hit,_⟩
      · exact s.level.trans eq.symm
      · exact (edge (s.level ▸ hit)).elim,good⟩,1⟩

theorem finish_ok (s : K.Store) (v : S s.exponent) (asc : K.count v=K.count s.data+1) :
    let z := finish s v asc
    z.ret.history=s.history+1 ∧ z.ret.live=K.lines v ∧
      z.time+z.ret.credit≤K.potential v+K.rebuildFactor*growthBank s.exponent (s.history+1)+1 := by
  unfold finish;dsimp only;split
  next edge =>
    let n := s.history+1
    let bound : K.count v≤n := asc ▸ Nat.succ_le_succ s.fits
    let build := K.rebuild v s.large n bound edge
    have ok := K.rebuild_ok v s.large n bound edge
    have end_ := (growth_release s.large edge).2
    have bank : build.time+K.potential build.ret≤K.rebuildFactor*growthBank s.exponent n := ok.2.2
    refine ⟨rfl,ok.2.1,?_⟩
    change build.time+1+(if n=0 then 0 else K.potential build.ret+K.rebuildFactor*growthBank (s.exponent+1) n)≤_
    have pos : n≠0 := Nat.succ_ne_zero _
    change growthBank (s.exponent+1) n=0 at end_
    rw [ite_eq_right pos,end_,Nat.mul_zero,Nat.add_zero];change _≤K.potential v+K.rebuildFactor*growthBank s.exponent n+1;omega
  next _ =>
    refine ⟨rfl,rfl,?_⟩
    change 1+(if s.history+1=0 then 0 else _)≤_
    rw [ite_eq_right (Nat.succ_ne_zero _)];exact le_of_eq (Nat.add_comm ..)

def Store.add (s : K.Store) (p : Point) (fresh : p∉s.live) : TimeM ℕ K.Store :=
  let room := (Nat.succ_le_succ s.fits).trans s.room
  let z := K.add s.data p s.large room fresh
  let closed := finish s z.ret (K.add_ok s.data p s.large room fresh).1
  ⟨closed.ret,z.time+closed.time+1⟩

def addFactor (K : EpochUpdates S E) := K.startup+300*(K.factor+K.rebuildFactor+1)

theorem Store.add_ok (s : K.Store) (p : Point) (fresh : p∉s.live) :
    let z := s.add p fresh
    z.ret.history=s.history+1 ∧ z.ret.live=Insert.insert p s.live ∧
      z.time+z.ret.credit≤s.credit+K.addFactor*logBudget (s.history+1) := by
  let n := s.history;let j := s.exponent;let L := logBudget (s.history+1)
  let room := (Nat.succ_le_succ s.fits).trans s.room
  let z := K.add s.data p s.large room fresh
  let ok := K.add_ok s.data p s.large room fresh
  let closed := finish s z.ret ok.1
  have done_ := finish_ok s z.ret ok.1
  have bound : j+1≤257*L := (congrArg (·+1) s.level).le.trans ((epochIndex_log n).trans (Nat.mul_le_mul_left 257 (Rebuild.logBudget_mono (Nat.le_succ _))))
  have lg : 1≤L := Nat.le_add_right ..
  have pay : z.time+K.potential z.ret≤K.potential s.data+K.factor*(j+1) := ok.2.2
  have end_ : closed.time+closed.ret.credit≤K.potential z.ret+K.rebuildFactor*growthBank j (n+1)+1 := done_.2.2
  have saved := Nat.mul_le_mul_left K.rebuildFactor (growth_deposit j n)
  have before : K.potential s.data+K.rebuildFactor*growthBank j n≤s.credit+K.startup := s.cover
  refine ⟨done_.1,done_.2.1.trans ok.2.1,?_⟩
  change z.time+closed.time+1+closed.ret.credit≤s.credit+(K.startup+300*(K.factor+K.rebuildFactor+1))*L
  have first := Nat.mul_le_mul_left K.factor bound
  have second := Nat.mul_le_mul_left K.rebuildFactor bound
  have init := Nat.mul_le_mul_left K.startup lg
  nlinarith only [pay,end_,saved,before,first,second,init,lg,Nat.zero_le (K.factor*L),Nat.zero_le (K.rebuildFactor*L)]

def Store.remove (s : K.Store) (p : Point) (present : p∈s.live) : TimeM ℕ K.Store :=
  let z := K.erase s.data p s.large present
  let ok := K.erase_ok s.data p s.large present
  ⟨⟨s.history,s.exponent,z.ret,s.level,ok.1.le.trans s.fits⟩,z.time+1⟩

def eraseFactor (K : EpochUpdates S E) := K.startup+K.factor*((E (256^4))^2+260)+2

theorem Store.remove_ok (s : K.Store) (p : Point) (present : p∈s.live) (mon : Monotone E) :
    let z := s.remove p present
    z.ret.history=s.history ∧ z.ret.live=s.live.erase p ∧
      z.time+z.ret.credit≤s.credit+K.eraseFactor*(boost E s.history+1) := by
  let j := s.exponent;let n := s.history
  let z := K.erase s.data p s.large present
  have ok := K.erase_ok s.data p s.large present
  have work : z.time+K.potential z.ret≤K.potential s.data+K.factor*((j+1)+(E (j^4))^2) := ok.2.2
  have old : K.potential s.data+K.rebuildFactor*growthBank j n≤s.credit+K.startup := s.cover
  have post : (s.remove p present).ret.credit≤K.potential z.ret+K.rebuildFactor*growthBank j n := by
    change (if n=0 then 0 else K.potential z.ret+K.rebuildFactor*growthBank j n)≤_;split
    · exact Nat.zero_le _
    · exact le_rfl
  have cap : (E (j^4))^2≤(E (256^4))^2+(E (secondaryCap n))^2 := by
    change (E (s.exponent^4))^2≤_;rw [s.level];exact Historical.exact_cap n mon
  have lg := (congrArg (·+1) s.level).le.trans (epochIndex_log n)
  change j+1≤257*logBudget n at lg
  have combined := Nat.mul_le_mul_left K.factor (Nat.add_le_add lg cap)
  refine ⟨rfl,ok.2.1,?_⟩
  change z.time+1+(s.remove p present).ret.credit≤s.credit+(K.startup+K.factor*((E (256^4))^2+260)+2)*((E (secondaryCap n))^2+logBudget n+1)
  nlinarith only [work,old,post,combined,Nat.zero_le (K.factor*(E (256^4))^2*(E (secondaryCap n))^2),
    Nat.zero_le (K.factor*(E (256^4))^2*logBudget n),Nat.zero_le (K.factor*(E (secondaryCap n))^2),
    Nat.zero_le (K.factor*logBudget n),Nat.zero_le (K.startup*(E (secondaryCap n))^2),Nat.zero_le (K.startup*logBudget n),
    Nat.zero_le ((E (secondaryCap n))^2),Nat.zero_le (logBudget n),Nat.zero_le K.factor]

end DCH.Parametric.EpochUpdates
