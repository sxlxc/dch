module

public import DCH.Kinetic.EpochRebuild

/-! Public traces of a capacity-bounded kinetic epoch. Transitions inspect
the operational return values and time counters. The sum of times for a
mixed trace is bounded with one potential, including every query. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic

structure EpochFrame {K H D} (P : Primary K) (A : Instance H D) (j : ℕ) where
  time : ℝ
  count : ℕ
  data : EpochState K H A j time
  valid : data.OK P count
  capacity : count ≤ 2^(j+1)

inductive EpochCall where
  | insert (a : Point) (address : Address)
  | erase (address : Address)
  | query (time : ℝ) (answer : Option Point)

inductive EpochStep {K H D} (P : Primary K) (A : Instance H D) (j : ℕ) :
    EpochFrame P A j → EpochCall × ℕ → EpochFrame P A j → Prop
  | insert (s : EpochFrame P A j) (a : Point) (fresh : a ∉ s.data.layer.live P)
      (v : EpochState K H A j s.time) (i : Address) (run : (s.data.insert P a).ret = some (v,i))
      (ok : v.OK P (s.count+1)) (cap : s.count+1 ≤ 2^(j+1)) :
      EpochStep P A j s (.insert a i,(s.data.insert P a).time) ⟨s.time,s.count+1,v,ok,cap⟩
  | erase (s : EpochFrame P A j) (i : Address) (present : (s.data.directory.lineAt i).isSome)
      (v : EpochState K H A j s.time) (run : (s.data.erase P i).ret = some v) (ok : v.OK P s.count) :
      EpochStep P A j s (.erase i,(s.data.erase P i).time) ⟨s.time,s.count,v,ok,s.capacity⟩
  | query (s : EpochFrame P A j) (u : ℝ) (hu : s.time ≤ u)
      (ok : (s.data.query P s.valid u hu).ret.1.OK P s.count) :
      EpochStep P A j s (.query u (s.data.query P s.valid u hu).ret.2,(s.data.query P s.valid u hu).time)
        ⟨u,s.count,(s.data.query P s.valid u hu).ret.1,ok,s.capacity⟩

def epochCalls {K H D} (P : Primary K) (A : Instance H D) (j : ℕ) :
    Cslib.LTS (EpochFrame P A j) (EpochCall × ℕ) := ⟨EpochStep P A j⟩

def epochBudget (D : ℕ → ℕ) (j : ℕ) : EpochCall → ℕ
  | .insert .. => j+1
  | .erase .. => j+1+D (2*blockCap j)
  | .query .. => 1

/-- For each legal input there is a successful transition. Every insertion
returns a fresh address, and querying returns a minimizer or the empty answer. -/
theorem epoch_total {K H D j} (P : Primary K) (A : Instance H D) (s : EpochFrame P A j)
    (large : 256 ≤ j) (mon : Monotone D) :
    (∀ a ∉ s.data.layer.live P, s.count+1 ≤ 2^(j+1) →
      ∃ i cost v, (epochCalls P A j).Tr s (.insert a i,cost) v ∧ i = s.data.directory.fresh) ∧
    (∀ i, (s.data.directory.lineAt i).isSome → ∃ cost v, (epochCalls P A j).Tr s (.erase i,cost) v) ∧
    (∀ u, s.time ≤ u → ∃ a cost v, (epochCalls P A j).Tr s (.query u a,cost) v ∧ Minimum (s.data.layer.live P) u a) := by
  refine ⟨?_,?_,?_⟩
  · intro a fresh cap
    obtain ⟨v,i,run,ok,_⟩ := s.data.insert_ok P s.valid a fresh large cap
    exact ⟨i,_,_,.insert s a fresh v i run ok cap,(EpochState.handles_insert P run).1⟩
  · intro i hi
    obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp hi
    obtain ⟨c,hc,ha,_⟩ := Directory.live_of_read hp
    obtain ⟨v,run,ok,_⟩ := s.data.erase_ok P s.valid mon i c hc ha large s.capacity
    exact ⟨_,_,.erase s i hi v run ok⟩
  · intro u hu
    obtain ⟨ok,_,minim,_⟩ := s.data.query_ok P s.valid u hu large s.capacity
    exact ⟨_,_,_,.query s u hu ok,minim⟩

theorem epoch_step_credit {K H D j} (P : Primary K) (A : Instance H D)
    (large : 256 ≤ j) (mon : Monotone D) {s v : EpochFrame P A j} {op cost}
    (step : (epochCalls P A j).Tr s (op,cost) v) :
    cost + v.data.credit P ≤ s.data.credit P + (3001*(A.factor+P.factor+1))*epochBudget D j op := by
  cases step with
  | insert a fresh v i run ok cap =>
    obtain ⟨w,k,hit,_,_,_,bound⟩ := s.data.insert_ok P s.valid a fresh large cap
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hit.symm.trans run))
    change _ + w.credit P ≤ _ + _*(j+1)
    nlinarith
  | erase i present v run ok =>
    obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp present
    obtain ⟨c,hc,ha,_⟩ := Directory.live_of_read hp
    obtain ⟨w,hit,_,_,bound⟩ := s.data.erase_ok P s.valid mon i c hc ha large s.capacity
    obtain rfl := Option.some.inj (hit.symm.trans run)
    change _ + w.credit P ≤ _ + _*(j+1+D (2*blockCap j))
    nlinarith
  | query u hu ok =>
    have bound := (s.data.query_ok P s.valid u hu large s.capacity).2.2.2
    change _ + (s.data.query P s.valid u hu).ret.1.credit P ≤ _ + _*1
    omega

theorem epoch_trace_bound {K H D j} (P : Primary K) (A : Instance H D) (large : 256 ≤ j) (mon : Monotone D)
    {s v : EpochFrame P A j} {ops states} (run : CostedTrace (epochCalls P A j) s ops v states) :
    traceTime ops + v.data.credit P ≤ s.data.credit P +
      (3001*(A.factor+P.factor+1))*traceBudget (fun _ op => epochBudget D j op) states ops :=
  potential_trace (Φ := fun x => x.data.credit P)
    (fun _ _ _ _ step => epoch_step_credit P A large mon step) run

end DCH.Kinetic
