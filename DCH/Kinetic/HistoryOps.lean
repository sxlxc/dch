module

public import DCH.Kinetic.HistoryHeap

/-! Public deletion and minimum queries of the unbounded insertion-history
heap. A first query may occur at any real time. Its one-time rebuild draws
on the bank deposited by prior insertions. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic

open Cslib.Algorithms.Lean Rebuild

def HistoryHeap.erase {K H D} {P : Primary K} {A : Instance H D} (s : HistoryHeap P A)
    (mon : Monotone D) (a : Point) : TimeM ℕ (HistoryHeap P A) :=
  let look := s.phase.find a
  if hit : look.ret then
    let member := (s.phase.find_ok a).1.1 hit
    let z := s.phase.erase a member s.large s.room.le mon
    let same := (s.phase.erase_ok a member s.large s.room.le mon).1
    ⟨⟨s.degreeIndex,s.time,z.ret,s.started,s.index_eq.trans (congrArg epochIndex same.symm)⟩,look.time+z.time+1⟩
  else ⟨s,look.time+1⟩

theorem HistoryHeap.erase_ok {K H D} {P : Primary K} {A : Instance H D} (s : HistoryHeap P A)
    (mon : Monotone D) (a : Point) (member : a ∈ s.phase.live) :
    let z := s.erase mon a
    let F := A.factor+P.factor+1
    z.ret.phase.data.history = s.phase.data.history ∧ z.ret.phase.live = s.phase.live.erase a ∧
      z.ret.clock = s.clock ∧ z.time+z.ret.credit ≤ s.credit +
        150000*F*(logBudget s.phase.data.history+D (2*blockCap s.degreeIndex)+1) := by
  obtain ⟨mem,findCost⟩ := s.phase.find_ok a
  let z := s.phase.erase a member s.large s.room.le mon
  obtain ⟨same,live,cost⟩ := s.phase.erase_ok a member s.large s.room.le mon
  unfold HistoryHeap.erase
  dsimp only; rw [dite_eq_left (mem.2 member)]
  refine ⟨same,live,rfl,?_⟩
  let n := s.phase.data.history
  let j := s.degreeIndex
  let F := A.factor+P.factor+1
  have jp := (congrArg (·+1) s.index_eq).le.trans (epochIndex_log n)
  have mx := Nat.mul_le_mul_left (500*F) jp
  have gf : A.factor ≤ F := by dsimp [F]; omega
  have lc := Nat.mul_le_mul_right (D (2*blockCap j)+1) gf
  have lf := Nat.mul_le_mul_right (logBudget n) (show 1 ≤ F from Nat.le_add_left ..)
  change (s.phase.find a).time + z.time + 1 + (z.ret.credit+64000*F*growthBank j z.ret.data.history +
    pendingBank F z.ret.data.history s.started) ≤
    s.phase.credit+64000*F*growthBank j n+pendingBank F n s.started+150000*F*(logBudget n+D (2*blockCap j)+1)
  change z.ret.data.history = n at same
  rw [same]
  change z.time+z.ret.credit ≤ s.phase.credit+(500*F)*(j+1) + A.factor*(D (2*blockCap j)+1) + 2*logBudget n+4 at cost
  change (s.phase.find a).time ≤ 2*logBudget n+4 at findCost
  change 500*F*(j+1) ≤ _ at mx
  have factor : 1 ≤ F := Nat.le_add_left ..
  nlinarith [Nat.zero_le (F*D (2*blockCap j))]

def Phase.publishQuery {K H D j t} {P : Primary K} {A : Instance H D} (v : Phase P A j t)
    (u : ℝ) (hu : t ≤ u) (index : j = epochIndex v.data.history) : TimeM ℕ (HistoryHeap P A × Option Point) :=
  let room := (epochIndex_room v.data.history).le.trans_eq (congrArg (fun k => (2:ℕ)^(k+1)) index.symm)
  let big := index ▸ epochIndex_large v.data.history
  let raw := v.query u hu big room
  let same := (v.query_ok u hu big room).1
  ⟨(⟨j,u,raw.ret.1,true,index.trans (congrArg epochIndex same.symm)⟩,raw.ret.2),raw.time+1⟩

theorem Phase.publishQuery_ok {K H D j t} {P : Primary K} {A : Instance H D} (v : Phase P A j t)
    (u : ℝ) (hu : t ≤ u) (index : j = epochIndex v.data.history) :
    let z := v.publishQuery u hu index
    z.ret.1.phase.data.history = v.data.history ∧ z.ret.1.phase.live = v.live ∧ z.ret.1.clock = some u ∧
      Minimum v.live u z.ret.2 ∧
      z.time+z.ret.1.credit ≤ v.credit + 64000*(A.factor+P.factor+1)*growthBank j v.data.history+A.factor+2 := by
  have room := (epochIndex_room v.data.history).le.trans_eq (congrArg (fun k => (2:ℕ)^(k+1)) index.symm)
  have big : 256 ≤ j := index ▸ epochIndex_large _
  let raw := v.query u hu big room
  obtain ⟨count,live,minimum,cost⟩ := v.query_ok u hu big room
  refine ⟨count,live,rfl,minimum,?_⟩
  change raw.time+1 + (raw.ret.1.credit+64000*(A.factor+P.factor+1)*growthBank j raw.ret.1.data.history + 0) ≤ _
  change raw.ret.1.data.history = v.data.history at count
  change raw.time+raw.ret.1.credit ≤ v.credit+A.factor+1 at cost
  rw [count]; omega

def HistoryHeap.query {K H D} {P : Primary K} {A : Instance H D} (s : HistoryHeap P A) (u : ℝ) :
    TimeM ℕ (HistoryHeap P A × Option Point) :=
  if s.started then
    if hu : s.time ≤ u then s.phase.publishQuery u hu s.index_eq else ⟨(s,none),1⟩
  else
    let z := s.phase.reset s.degreeIndex u s.large s.large s.room.le
    let eq := (s.phase.reset_ok s.degreeIndex u s.large s.large s.room.le).1
    let q := z.ret.publishQuery u le_rfl (s.index_eq.trans (congrArg epochIndex eq.symm))
    ⟨q.ret,z.time+q.time+1⟩

set_option exponentiation.threshold 400 in
theorem HistoryHeap.query_ok {K H D} {P : Primary K} {A : Instance H D} (s : HistoryHeap P A)
    (u : ℝ) (later : MonotoneTime s.clock u) :
    let z := s.query u
    let F := A.factor+P.factor+1
    z.ret.1.phase.data.history = s.phase.data.history ∧ z.ret.1.phase.live = s.phase.live ∧
      z.ret.1.clock = some u ∧ Minimum s.phase.live u z.ret.2 ∧
      z.time+z.ret.1.credit ≤ s.credit + 2^300*F := by
  unfold HistoryHeap.query
  cases started : s.started with
  | true =>
    have hu : s.time ≤ u := later s.time (by simp [clock,started])
    rw [ite_eq_left rfl,dite_eq_left hu]
    obtain ⟨cnt,live,clk,minim,cost⟩ := s.phase.publishQuery_ok u hu s.index_eq
    refine ⟨cnt,live,clk,minim,cost.trans ?_⟩
    unfold credit; simp only [pendingBank,started,ite_true,add_zero]
    have c : 2 ≤ (2:ℕ)^300 := by norm_num
    have f := Nat.mul_le_mul_right (A.factor+P.factor+1) c
    omega
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    let j := s.degreeIndex
    let n := s.phase.data.history
    let F := A.factor+P.factor+1
    let z := s.phase.reset j u s.large s.large s.room.le
    obtain ⟨cnt,live,cost⟩ := s.phase.reset_ok j u s.large s.large s.room.le
    change z.ret.data.history = n at cnt
    have index := s.index_eq.trans (congrArg epochIndex cnt.symm)
    let q := z.ret.publishQuery u le_rfl index
    obtain ⟨hist,set,clk,minim,pay⟩ := z.ret.publishQuery_ok u le_rfl index
    change z.ret.live = s.phase.live at live
    refine ⟨hist.trans cnt,set.trans live,clk,live ▸ minim,?_⟩
    have afford := first_query_allowance n
    change n*(epochIndex n+1)+2^epochIndex n+2^epochIndex n+1 ≤ _ at afford
    have ji : j = epochIndex n := s.index_eq
    rw [←ji] at afford
    have funds := Nat.mul_le_mul_left (8000*F) afford
    have scale : 8000*(2*2^256+1)+4 ≤ (2:ℕ)^300 := by norm_num
    have startup := Nat.mul_le_mul_right F scale
    have big : A.factor+4 ≤ 4*F := by dsimp [F]; omega
    change q.time+q.ret.1.credit ≤ z.ret.credit + 64000*F*growthBank j z.ret.data.history+A.factor+2 at pay
    rw [cnt] at pay
    change z.time+z.ret.credit ≤ (8000*F)*(n*(j+1)+2^j+2^j+1) at cost
    change z.time+q.time+1+q.ret.1.credit ≤
      s.phase.credit + 64000*F*growthBank j n + pendingBank F n s.started + 2^300*F
    rw [started]
    simp only [pendingBank,Bool.false_eq_true,ite_false]
    linarith only [cost,pay,funds,startup,big,Nat.zero_le s.phase.credit]

end DCH.Kinetic
