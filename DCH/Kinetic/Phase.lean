module

public import DCH.Kinetic.Growth

/-! A verified epoch can be threaded through computations by reading the
returned state of each actual operation. Only successful calls are packaged;
the proofs of successful return are erased. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic

open Cslib.Algorithms.Lean

def checkedRun {X : Type} (z : TimeM ℕ (Option X)) (R : X → Prop) (total : ∃ x, z.ret = some x ∧ R x) :
    TimeM ℕ {x // R x} :=
  let get := z.ret.get (by obtain ⟨x,hit,_⟩ := total; simp [hit])
  have ok : R get := by obtain ⟨x,hit,hx⟩ := total; simpa [get,hit] using hx
  ⟨⟨get,ok⟩,z.time⟩

theorem checkedRun_eq {X : Type} (z : TimeM ℕ (Option X)) (R : X → Prop) (total) :
    z.ret = some (checkedRun z R total).ret.val := (Option.some_get _).symm

structure Phase {K H D} (P : Primary K) (A : Instance H D) (j : ℕ) (t : ℝ) where
  data : Indexed K H A j t
  valid : data.OK P

def Phase.live {K H D j t} {P : Primary K} {A : Instance H D} (s : Phase P A j t) :=
  s.data.store.state.layer.live P

def Phase.credit {K H D j t} {P : Primary K} {A : Instance H D} (s : Phase P A j t) :=
  s.data.store.state.credit P

def Phase.find {K H D j t} {P : Primary K} {A : Instance H D} (s : Phase P A j t) (a : Point) : TimeM ℕ Bool :=
  let hit := LineMap.lookup s.data.index a
  ⟨decide ((hit.ret.bind s.data.store.read) = some a),hit.time+3⟩

theorem Phase.find_ok {K H D j t} {P : Primary K} {A : Instance H D} (s : Phase P A j t) (a : Point) :
    ((s.find a).ret = true ↔ a ∈ s.live) ∧ (s.find a).time ≤ 2*logBudget s.data.history+4 := by
  obtain ⟨key,cost⟩ := LineMap.lookup_ok s.data.index a
  have lg := Rebuild.logBudget_mono s.valid.size
  refine ⟨?_,by change (LineMap.lookup s.data.index a).time+3 ≤ _; omega⟩
  simp only [find,decide_eq_true_eq,key,Option.bind_eq_some_iff]
  rw [Phase.live,s.valid.visible]
  exact ⟨fun ⟨i,_,hit⟩ => ⟨i,hit⟩,fun ⟨i,hit⟩ => ⟨i,s.valid.named i a hit,hit⟩⟩

def Phase.add {K H D j t} {P : Primary K} {A : Instance H D} (s : Phase P A j t) (a : Point)
    (fresh : a ∉ s.live) (large : 256 ≤ j) (room : s.data.history < 2^(j+1)) :
    TimeM ℕ (Phase P A j t) :=
  let z := s.data.add P a
  let run := checkedRun z (Indexed.OK P) (by
    obtain ⟨v,step,ok,_⟩ := s.data.add_ok P s.valid a fresh large (Nat.succ_le_of_lt (s.valid.bound.trans_lt room))
    exact ⟨v,step,ok⟩)
  ⟨⟨run.ret.1,run.ret.2⟩,run.time⟩

theorem Phase.add_ok {K H D j t} {P : Primary K} {A : Instance H D} (s : Phase P A j t) (a : Point)
    (fresh : a ∉ s.live) (large : 256 ≤ j) (room : s.data.history < 2^(j+1)) :
    let z := s.add a fresh large room
    z.ret.data.history = s.data.history+1 ∧ z.ret.live = insert a s.live ∧
      z.time+z.ret.credit ≤ s.credit+3000*(A.factor+P.factor+1)*j+2*logBudget s.data.history+6 := by
  obtain ⟨v,step,vok,cnt,live,cost⟩ := s.data.add_ok P s.valid a fresh large (Nat.succ_le_of_lt (s.valid.bound.trans_lt room))
  let z := s.add a fresh large room
  have eq : (s.data.add P a).ret = some z.ret.data := checkedRun_eq _ (Indexed.OK P) ⟨v,step,vok⟩
  obtain rfl := Option.some.inj (eq.symm.trans step)
  exact ⟨cnt,live,cost⟩

def Phase.erase {K H D j t} {P : Primary K} {A : Instance H D} (s : Phase P A j t) (a : Point)
    (member : a ∈ s.live) (large : 256 ≤ j) (room : s.data.history ≤ 2^(j+1)) (mon : Monotone D) :
    TimeM ℕ (Phase P A j t) :=
  let z := s.data.erase P a
  let run := checkedRun z (Indexed.OK P) (by
    obtain ⟨v,step,ok,_⟩ := s.data.erase_ok P s.valid a member large (s.valid.bound.trans room) mon
    exact ⟨v,step,ok⟩)
  ⟨⟨run.ret.1,run.ret.2⟩,run.time⟩

theorem Phase.erase_ok {K H D j t} {P : Primary K} {A : Instance H D} (s : Phase P A j t) (a : Point)
    (member : a ∈ s.live) (large : 256 ≤ j) (room : s.data.history ≤ 2^(j+1)) (mon : Monotone D) :
    let z := s.erase a member large room mon
    z.ret.data.history = s.data.history ∧ z.ret.live = s.live.erase a ∧
      z.time+z.ret.credit ≤ s.credit + (500*(A.factor+P.factor+1))*(j+1) + A.factor*(D (2*blockCap j)+1) +
        2*logBudget s.data.history+4 := by
  obtain ⟨v,step,vok,cnt,live,cost⟩ := s.data.erase_ok P s.valid a member large (s.valid.bound.trans room) mon
  let z := s.erase a member large room mon
  have eq : (s.data.erase P a).ret = some z.ret.data := checkedRun_eq _ (Indexed.OK P) ⟨v,step,vok⟩
  obtain rfl := Option.some.inj (eq.symm.trans step)
  exact ⟨cnt,live,cost⟩

def Phase.reset {K H D j t} {P : Primary K} {A : Instance H D} (s : Phase P A j t) (k : ℕ) (u : ℝ)
    (large : 256 ≤ j) (big : 256 ≤ k) (room : s.data.history ≤ 2^(k+1)) : TimeM ℕ (Phase P A k u) :=
  let z := s.data.rebuildAt P k u
  let run := checkedRun z (Indexed.OK P) (by
    obtain ⟨v,step,ok,_⟩ := s.data.rebuildAt_ok P s.valid large k big u room
    exact ⟨v,step,ok⟩)
  ⟨⟨run.ret.1,run.ret.2⟩,run.time⟩

theorem Phase.reset_ok {K H D j t} {P : Primary K} {A : Instance H D} (s : Phase P A j t) (k : ℕ) (u : ℝ)
    (large : 256 ≤ j) (big : 256 ≤ k) (room : s.data.history ≤ 2^(k+1)) :
    let z := s.reset k u large big room
    z.ret.data.history = s.data.history ∧ z.ret.live = s.live ∧
    z.time+z.ret.credit ≤ (8000*(A.factor+P.factor+1))*(s.data.history*(k+1)+2^j+2^k+1) := by
  obtain ⟨v,step,vok,cnt,live,cost⟩ := s.data.rebuildAt_ok P s.valid large k big u room
  let z := s.reset k u large big room
  have eq : (s.data.rebuildAt P k u).ret = some z.ret.data := checkedRun_eq _ (Indexed.OK P) ⟨v,step,vok⟩
  obtain rfl := Option.some.inj (eq.symm.trans step)
  exact ⟨cnt,live,cost⟩

def Phase.query {K H D j t} {P : Primary K} {A : Instance H D} (s : Phase P A j t) (u : ℝ)
    (hu : t ≤ u) (large : 256 ≤ j) (room : s.data.history ≤ 2^(j+1)) :
    TimeM ℕ (Phase P A j u × Option Point) :=
  let z := s.data.query P s.valid u hu
  let ok := (s.data.query_ok P s.valid u hu large (s.valid.bound.trans room)).1
  ⟨(⟨z.ret.1,ok⟩,z.ret.2),z.time⟩

theorem Phase.query_ok {K H D j t} {P : Primary K} {A : Instance H D} (s : Phase P A j t) (u : ℝ)
    (hu : t ≤ u) (large : 256 ≤ j) (room : s.data.history ≤ 2^(j+1)) :
    let z := s.query u hu large room
    z.ret.1.data.history = s.data.history ∧ z.ret.1.live = s.live ∧ Minimum s.live u z.ret.2 ∧
      z.time+z.ret.1.credit ≤ s.credit+A.factor+1 :=
  (s.data.query_ok P s.valid u hu large (s.valid.bound.trans room)).2

end DCH.Kinetic
