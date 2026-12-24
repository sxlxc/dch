module

public import DCH.Kinetic.Phase

/-! The insertion-history heap grows without a prescribed capacity. The old
degree is used for the last insertion of each epoch, then the survivors are
reinstalled in the next-degree structure before the operation returns. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic

open Cslib.Algorithms.Lean Rebuild

structure HistoryHeap {K H D} (P : Primary K) (A : Instance H D) where
  degreeIndex : ℕ
  time : ℝ
  phase : Phase P A degreeIndex time
  started : Bool
  index_eq : degreeIndex = epochIndex phase.data.history

def pendingBank (F n : ℕ) (started : Bool) :=
  if started then 0 else 12800000*F*(bank n+n)

def HistoryHeap.credit {K H D} {P : Primary K} {A : Instance H D} (s : HistoryHeap P A) :=
  let F := A.factor+P.factor+1
  s.phase.credit + 64000*F*growthBank s.degreeIndex s.phase.data.history +
    pendingBank F s.phase.data.history s.started

def HistoryHeap.clock {K H D} {P : Primary K} {A : Instance H D} (s : HistoryHeap P A) :=
  if s.started then some s.time else none

theorem HistoryHeap.large {K H D} {P : Primary K} {A : Instance H D} (s : HistoryHeap P A) : 256 ≤ s.degreeIndex :=
  s.index_eq ▸ epochIndex_large _

theorem HistoryHeap.room {K H D} {P : Primary K} {A : Instance H D} (s : HistoryHeap P A) :
    s.phase.data.history < 2^(s.degreeIndex+1) :=
  (epochIndex_room _).trans_eq (congrArg (fun j => (2:ℕ)^(j+1)) s.index_eq.symm)

def HistoryHeap.empty {K H D} (P : Primary K) (A : Instance H D) (t : Option ℝ) : HistoryHeap P A :=
  ⟨256,t.getD 0,⟨Indexed.empty P A 256 _,Indexed.empty_ok ..⟩,t.isSome,rfl⟩

theorem pending_add (F n : ℕ) (started : Bool) :
    pendingBank F (n+1) started ≤ pendingBank F n started + 12800000*F*(logBudget (n+1)+1) := by
  cases started <;> simp [pendingBank,bank]; nlinarith

/-- At a capacity boundary the new exponent is exactly one higher. -/
theorem index_at_boundary {n j : ℕ} (large : 256 ≤ j) (boundary : n = 2^(j+1)) :
    epochIndex n = j+1 := by
  rw [epochIndex,boundary,Nat.log_pow (by decide : 1<2),max_eq_right (by omega)]

def HistoryHeap.finish {K H D} {P : Primary K} {A : Instance H D} (s : HistoryHeap P A)
    (v : Phase P A s.degreeIndex s.time) (inc : v.data.history = s.phase.data.history+1) :
    TimeM ℕ (HistoryHeap P A) :=
  if boundary : v.data.history = 2^(s.degreeIndex+1) then
    let room : v.data.history ≤ 2^((s.degreeIndex+1)+1) := boundary ▸ Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    let reset := v.reset (s.degreeIndex+1) s.time s.large (s.large.trans (Nat.le_succ _)) room
    let count := (v.reset_ok ..).1
    ⟨⟨_,s.time,reset.ret,s.started,by
        rw [show reset.ret.data.history = v.data.history from count,index_at_boundary s.large boundary]⟩,reset.time+1⟩
  else
    ⟨⟨_,s.time,v,s.started,by
        rcases epochIndex_step s.phase.data.history with eq|⟨cap,_⟩
        · rw [inc,eq]; exact s.index_eq
        · exact False.elim (boundary (inc.trans (cap.trans (congrArg (fun j => (2:ℕ)^(j+1)) s.index_eq.symm))))⟩,1⟩

theorem HistoryHeap.finish_ok {K H D} {P : Primary K} {A : Instance H D} (s : HistoryHeap P A)
    (v : Phase P A s.degreeIndex s.time) (inc : v.data.history = s.phase.data.history+1) :
    let z := s.finish v inc
    let F := A.factor+P.factor+1
    z.ret.phase.data.history = v.data.history ∧ z.ret.phase.live = v.live ∧ z.ret.clock = s.clock ∧
      z.time+z.ret.credit ≤ v.credit + 64000*F*growthBank s.degreeIndex v.data.history +
        pendingBank F v.data.history s.started+1 := by
  unfold finish
  split
  next boundary =>
    let big := s.large.trans (Nat.le_succ _)
    have room : v.data.history ≤ 2^((s.degreeIndex+1)+1) := boundary ▸ Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    let z := v.reset (s.degreeIndex+1) s.time s.large big room
    obtain ⟨cnt,live,cost⟩ := v.reset_ok (s.degreeIndex+1) s.time s.large big room
    change z.ret.data.history = v.data.history at cnt
    let F := A.factor+P.factor+1
    obtain ⟨release,zero⟩ := growth_release s.large boundary
    have reserve := Nat.mul_le_mul_left (8000*F) release
    refine ⟨cnt,live,rfl,?_⟩
    change z.time+1+(z.ret.credit+64000*F*growthBank (s.degreeIndex+1) z.ret.data.history +
      pendingBank F z.ret.data.history s.started) ≤ _
    rw [cnt,zero,mul_zero,add_zero]
    change z.time+z.ret.credit ≤ 8000*F*_ at cost
    change _ ≤ v.credit+64000*F*growthBank s.degreeIndex v.data.history +pendingBank F v.data.history s.started+1
    nlinarith
  next => exact ⟨rfl,rfl,rfl,by exact (Nat.add_comm 1 _).le⟩

def HistoryHeap.add {K H D} {P : Primary K} {A : Instance H D} (s : HistoryHeap P A) (a : Point) :
    TimeM ℕ (HistoryHeap P A) :=
  let present := s.phase.find a
  if hit : present.ret then ⟨s,present.time+1⟩ else
    let fresh := fun mem => hit ((s.phase.find_ok a).1.2 mem)
    let next := s.phase.add a fresh s.large s.room
    let close := s.finish next.ret (s.phase.add_ok a fresh s.large s.room).1
    ⟨close.ret,present.time+next.time+close.time+2⟩

theorem HistoryHeap.add_ok {K H D} {P : Primary K} {A : Instance H D} (s : HistoryHeap P A) (a : Point)
    (fresh : a ∉ s.phase.live) :
    let z := s.add a
    let F := A.factor+P.factor+1
    z.ret.phase.data.history = s.phase.data.history+1 ∧ z.ret.phase.live = insert a s.phase.live ∧
      z.ret.clock = s.clock ∧ z.time+z.ret.credit ≤ s.credit + 50000000*F*logBudget (s.phase.data.history+1) := by
  let n := s.phase.data.history
  let j := s.degreeIndex
  let F := A.factor+P.factor+1
  obtain ⟨mem,findCost⟩ := s.phase.find_ok a
  let add := s.phase.add a fresh s.large s.room
  obtain ⟨inc,live,cost⟩ := s.phase.add_ok a fresh s.large s.room
  change add.ret.data.history = n+1 at inc
  let close := s.finish add.ret inc
  obtain ⟨hist,res,clock,pay⟩ := s.finish_ok add.ret inc
  change close.time+close.ret.credit ≤ add.ret.credit + 64000*F*growthBank j add.ret.data.history +
    pendingBank F add.ret.data.history s.started+1 at pay
  rw [inc] at pay
  have no : (s.phase.find a).ret ≠ true := fun h => fresh (mem.1 h)
  unfold HistoryHeap.add
  dsimp only
  rw [dite_eq_right no]
  refine ⟨hist.trans inc,res.trans live,clock,?_⟩
  have dep := Nat.mul_le_mul_left (64000*F) (growth_deposit j n)
  have added := pending_add F n s.started
  have lg := logBudget_mono (Nat.le_succ n)
  have jp : j+1 ≤ 257*logBudget (n+1) := by
    change s.degreeIndex+1 ≤ _
    exact (congrArg (·+1) s.index_eq).le.trans ((epochIndex_log n).trans (Nat.mul_le_mul_left 257 lg))
  have ad := Nat.mul_le_mul_left (67000*F) jp
  have nonneg : 1 ≤ F := Nat.le_add_left ..
  have scale := Nat.mul_le_mul_right (logBudget (n+1)) nonneg
  have lp : 1 ≤ logBudget (n+1) := Nat.le_add_right ..
  have hin := Nat.mul_le_mul_left F lp
  change (s.phase.find a).time + add.time + close.time + 2 + close.ret.credit ≤
    s.phase.credit + 64000*F*growthBank j n + pendingBank F n s.started + 50000000*F*logBudget (n+1)
  change add.time+add.ret.credit ≤ s.phase.credit+3000*F*j+2*logBudget n+6 at cost
  change (s.phase.find a).time ≤ 2*logBudget n+4 at findCost
  nlinarith

end DCH.Kinetic
