module

public import DCH.Parametric.GlobalGrowth

/-! Historical-size public updates of the epoch composition. The
secondary deletion function is evaluated at the exact fourth power of
the size logarithm, without moving a multiplicative constant inside
an arbitrary monotone function. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.Historical
open Kinetic IntervalTree Cslib.Algorithms.Lean
open scoped Classical
variable {σ : Type} {ops : Merger.Operations σ} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {V : Type} {E : ℕ→ℕ} {hs : Merger.Spec ops rep φ C} {hp : VerticalHeap V E}
  {point : ℕ→Point} {tag : Point→ℕ} {U : Set Point}

def startup (hs : Merger.Spec ops rep φ C) (hp : VerticalHeap V E) := Dynamic.fixedFactor hs hp*2^256*256

theorem funded_zero (s : Historical hs hp point tag U) (gen : PairSeparated U) (mon : Monotone E)
    (zero : s.history=0) : s.phase.balance≤startup hs hp := by
  obtain ⟨ps,d,cs,t,prim,run,within⟩ := s.phase.history
  have reach := run.volume.1.entries.1
  have eq : s.phase.count=ps.length := reach.counts.1
  have bound : s.phase.count≤0 := zero ▸ s.bound
  have del := reach.counts.2.1
  have small : ps.length=0 := by omega
  have nil : d=0 := by omega
  have j : s.exponent=256 := s.exponent_eq.trans (zero ▸ rfl)
  obtain ⟨a,w,total⟩ := Dynamic.priced_path run within gen s.large mon
  rw [small,nil,j] at total
  simp only [Nat.zero_add,Nat.zero_mul,Nat.add_zero] at total
  exact (Dynamic.least w).trans ((Nat.le_add_left _ _).trans (total.le.trans_eq (Nat.mul_assoc ..).symm))

theorem bank_available (s : Historical hs hp point tag U) (gen : PairSeparated U) (mon : Monotone E) :
    s.escrow≤s.credit+startup hs hp := by
  by_cases z : s.history=0
  · have spent := s.funded_zero gen mon z
    have zero : growthBank s.exponent s.history=0 := by rw [z];simp [growthBank]
    rw [credit,ite_eq_left z,Nat.zero_add,escrow,zero,Nat.mul_zero,Nat.add_zero];exact spent
  · simp [credit,z]

def registerAny (s : Historical hs hp point tag U) (p : Point)
    (fresh : p∉s.live) (ticket : point (tag p)=p) (permit : p∈U) : TimeM ℕ (Historical hs hp point tag U) :=
  let room := (Nat.succ_le_succ s.bound).trans s.room
  let step := s.phase.install p s.large room fresh ticket permit
  let closed := s.finishAny step.ret (s.phase.data.outer.add p s.large room fresh).count
  ⟨closed.ret,step.time+closed.time+1⟩

abbrev register (s : Historical hs hp point tag U) (_gen : PairSeparated U) (_mon : Monotone E)
    (p : Point) (fresh : p∉s.live) (ticket : point (tag p)=p) (permit : p∈U) := s.registerAny p fresh ticket permit

theorem registerAny_shape (s : Historical hs hp point tag U) (p : Point) (fresh ticket permit) :
    let z := s.registerAny p fresh ticket permit
    z.ret.history=s.history+1 ∧ z.ret.live=Insert.insert p s.live := by
  let room := (Nat.succ_le_succ s.bound).trans s.room
  let step := s.phase.install p s.large room fresh ticket permit
  let primary := s.phase.data.outer.add p s.large room fresh
  obtain ⟨count,live⟩ := s.finishAny_shape step.ret primary.count
  exact ⟨count,live.trans primary.geometry⟩

def addFactor (hs : Merger.Spec ops rep φ C) (hp : VerticalHeap V E) :=
  startup hs hp+300*(Dynamic.fixedFactor hs hp+growthFactor hs hp+1)

theorem register_ok (s : Historical hs hp point tag U) (gen : PairSeparated U) (mon : Monotone E) (p : Point)
    (fresh ticket permit) :
    let z := s.register gen mon p fresh ticket permit
    z.ret.history=s.history+1 ∧ z.ret.live=Insert.insert p s.live ∧
      z.time+z.ret.credit≤s.credit+addFactor hs hp*logBudget (s.history+1) := by
  let n := s.history
  let j := s.exponent
  let F := Dynamic.fixedFactor hs hp
  let G := growthFactor hs hp
  let room := (Nat.succ_le_succ s.bound).trans s.room
  let step := s.phase.install p s.large room fresh ticket permit
  let ok := s.phase.install_ok gen mon p s.large room fresh ticket permit
  let closed := s.finish gen mon step.ret ok.1
  have next := s.finish_ok gen mon step.ret ok.1
  let L := logBudget (n+1)
  have positive : 1≤L := Nat.le_add_right ..
  have bound : j+1≤257*L := (congrArg (·+1) s.exponent_eq).le.trans ((epochIndex_log n).trans (Nat.mul_le_mul_left 257 (Rebuild.logBudget_mono (Nat.le_succ n))))
  have localLog : logBudget s.phase.count≤L := Rebuild.logBudget_mono (s.bound.trans (Nat.le_succ _))
  have escrow := s.bank_available gen mon
  change s.phase.balance+G*growthBank j n≤s.credit+startup hs hp at escrow
  have reserve := Nat.mul_le_mul_left G (growth_deposit j n)
  have paid : step.time+step.ret.balance≤s.phase.balance+F*j+2*logBudget s.phase.count+3 := ok.2.2
  have closePaid : closed.time+closed.ret.credit≤step.ret.balance+G*growthBank j (n+1)+1 := next.2.2
  refine ⟨next.1,next.2.1.trans ok.2.1,?_⟩
  change step.time+closed.time+1+closed.ret.credit≤s.credit+(startup hs hp+300*(F+G+1))*L
  have f := Nat.mul_le_mul_left F bound
  have g := Nat.mul_le_mul_left G bound
  have payStart := Nat.mul_le_mul_left (startup hs hp) positive
  nlinarith only [paid,closePaid,escrow,reserve,f,g,payStart,localLog,positive,Nat.zero_le F,Nat.zero_le G,Nat.zero_le (F*L),Nat.zero_le (G*L)]

def remove (s : Historical hs hp point tag U) (p : Point) (member : p∈s.live) : TimeM ℕ (Historical hs hp point tag U) :=
  let step := s.phase.remove p member s.large
  let eq : step.ret.count=s.phase.count := by
    have k := s.phase.actual_hit p member
    let hit := checkedRun (s.phase.hit p) (s.phase.LiveHit p) k
    exact (s.phase.data.outer.erase hit.ret.1.1 hit.ret.1.2 hit.ret.2.1 hit.ret.2.2.1 s.large Rebuild.logBudget_mono).count
  ⟨⟨s.history,s.exponent,step.ret,s.exponent_eq,eq.le.trans s.bound⟩,step.time+1⟩

theorem exact_cap (n : ℕ) (mon : Monotone E) :
    (E ((epochIndex n)^4))^2≤(E (256^4))^2+(E (secondaryCap n))^2 := by
  by_cases small : Nat.log 2 n≤256
  · rw [epochIndex,max_eq_left small];omega
  · rw [epochIndex,max_eq_right (le_of_not_ge small)]
    have bound : Nat.log 2 n≤logBudget n := (Nat.log_mono_right (Nat.le_succ n)).trans ((Nat.log_le_clog ..).trans (Nat.le_add_left ..))
    exact (Nat.pow_le_pow_left (mon (Nat.pow_le_pow_left bound 4)) 2).trans (Nat.le_add_left ..)

def removeFactor (hs : Merger.Spec ops rep φ C) (hp : VerticalHeap V E) :=
  startup hs hp+Dynamic.fixedFactor hs hp*((E (256^4))^2+1)+8

theorem remove_ok (s : Historical hs hp point tag U) (gen : PairSeparated U) (mon : Monotone E) (p : Point) (member) :
    let z := s.remove p member
    z.ret.history=s.history ∧ z.ret.live=s.live.erase p ∧
      z.time+z.ret.credit≤s.credit+removeFactor hs hp*(boost E s.history+1) := by
  let j := s.exponent
  let n := s.history
  let F := Dynamic.fixedFactor hs hp
  let G := growthFactor hs hp
  let step := s.phase.remove p member s.large
  obtain ⟨_,live,work⟩ := s.phase.remove_ok gen mon p member s.large
  change step.time+step.ret.balance≤s.phase.balance+F*(E (j^4))^2+2*logBudget s.phase.count+4 at work
  have bank := s.bank_available gen mon
  change s.phase.balance+G*growthBank j n≤s.credit+startup hs hp at bank
  have bound : (s.remove p member).ret.credit≤step.ret.balance+G*growthBank j n := by
    change (if n=0 then 0 else _)≤_
    split
    · exact Nat.zero_le _
    · exact le_rfl
  have cap : (E (j^4))^2≤(E (256^4))^2+(E (secondaryCap n))^2 := by change (E (s.exponent^4))^2≤_;rw [s.exponent_eq];exact exact_cap n mon
  have sub := Nat.mul_le_mul_left F cap
  have lg : logBudget s.phase.count≤logBudget n := Rebuild.logBudget_mono s.bound
  refine ⟨rfl,live,?_⟩
  change step.time+1+(s.remove p member).ret.credit≤s.credit+(startup hs hp+F*((E (256^4))^2+1)+8)*((E (secondaryCap n))^2+logBudget n+1)
  nlinarith only [work,bank,bound,sub,lg,Nat.zero_le (F*(E (256^4))^2*(E (secondaryCap n))^2),
    Nat.zero_le (F*logBudget n),Nat.zero_le (F*(E (256^4))^2*logBudget n),Nat.zero_le (startup hs hp*logBudget n),
    Nat.zero_le (startup hs hp*(E (secondaryCap n))^2),Nat.zero_le F,Nat.zero_le (logBudget n),Nat.zero_le ((E (secondaryCap n))^2)]

end DCH.Parametric.Outer.Catalog.Historical
