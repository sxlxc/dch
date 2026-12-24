module

public import DCH.Kinetic.BaseCredit

/-! The bootstrap's base heap retains the complete list of inputs next to
the insertion-only hull. Deletion scans this list and rebuilds the hull
by inserting its survivors, restoring its cache at the current time. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic

open Cslib.Algorithms.Lean Tournament Rebuild

def Incremental.load {K} (I : Incremental K) (s : K) : List Point → TimeM ℕ K
  | [] => ⟨s,1⟩
  | p::ps =>
    let put := I.insert s p
    let rest := I.load put.ret ps
    ⟨rest.ret,put.time+rest.time+1⟩

theorem Incremental.load_ok {K} (I : Incremental K) (xs : List Point) {s S} (ok : I.rep s S)
    (nd : xs.Nodup) (fresh : ∀ p ∈ xs, p ∉ S) {N : ℕ} (room : S.card+xs.length ≤ N) :
    let z := I.load s xs
    I.rep z.ret (S ∪ xs.toFinset) ∧ z.time + I.potential z.ret (S ∪ xs.toFinset) ≤
      I.potential s S + xs.length*(I.factor*logBudget N+1)+1 := by
  induction xs generalizing s S with
  | nil => simpa [load,Nat.add_comm] using ok
  | cons p ps ih =>
    obtain ⟨out,rest⟩ := List.nodup_cons.mp nd
    have miss := fresh p (by simp)
    obtain ⟨rep,pay⟩ := I.insert_ok ok p miss
    have card := Finset.card_insert_of_notMem miss
    have sroom : (Insert.insert p S).card + ps.length ≤ N := by rw [card]; simp at room; omega
    obtain ⟨valid,w⟩ := ih rep rest (fun q hq => by
      rw [Finset.mem_insert,not_or]
      exact ⟨fun eq => out (eq ▸ hq),fresh q (by simp [hq])⟩) sroom
    have hr : S ∪ (p::ps).toFinset = Insert.insert p S ∪ ps.toFinset := by ext q; simp
    rw [hr]
    refine ⟨valid,?_⟩
    have m := Nat.mul_le_mul_left I.factor (logBudget_mono (show S.card+1 ≤ N by omega))
    change (I.insert s p).time+(I.load (I.insert s p).ret ps).time+1 + I.potential (I.load (I.insert s p).ret ps).ret (Insert.insert p S ∪ ps.toFinset) ≤ _
    rw [List.length_cons,Nat.succ_mul ps.length]; omega

structure BaseStore (K : Type) where
  chain : K
  inputs : List Point
  time : Option ℝ
  cache : Option Record

def BaseStore.contents {K} (s : BaseStore K) := s.inputs.toFinset

def cacheOK (S : Finset Point) (v : Option Record) : Option ℝ → Prop
  | none => v = none
  | some t => SeekOK S t v

def BaseStore.Rep {K} (I : Incremental K) (s : BaseStore K) (S : Finset Point) (t : Option ℝ) (n : ℕ) : Prop :=
  s.contents = S ∧ s.time = t ∧ s.inputs.Nodup ∧ S.card ≤ n ∧ I.rep s.chain S ∧ cacheOK S s.cache t

def BaseStore.credit {K} (I : Incremental K) (s : BaseStore K) :=
  I.potential s.chain s.contents + I.factor*searchBank s.contents.card (baseUnits s.contents s.time)

def Incremental.seekAt {K} (I : Incremental K) (s : K) : Option ℝ → TimeM ℕ (Option Record)
  | none => ⟨none,0⟩
  | some t => I.seek s t

theorem Incremental.seekAt_ok {K} (I : Incremental K) {s S} (ok : I.rep s S) (t : Option ℝ) :
    cacheOK S (I.seekAt s t).ret t ∧ (I.seekAt s t).time ≤ I.factor*logBudget S.card := by
  cases t with
  | none => exact ⟨rfl,Nat.zero_le _⟩
  | some t => exact I.seek_ok ok t

def BaseStore.add {K} (I : Incremental K) (s : BaseStore K) (p : Point) : TimeM ℕ (BaseStore K) :=
  let b := I.insert s.chain p
  let q := I.seekAt b.ret s.time
  ⟨⟨b.ret,p::s.inputs,s.time,q.ret⟩,b.time+q.time+2⟩

def BaseStore.erase {K} (I : Incremental K) (s : BaseStore K) (p : Point) : TimeM ℕ (BaseStore K) :=
  let kept := s.inputs.erase p
  let built := I.load I.empty kept
  let q := I.seekAt built.ret s.time
  ⟨⟨built.ret,kept,s.time,q.ret⟩,s.inputs.length + I.space s.chain + built.time + q.time + 2⟩

theorem BaseStore.add_ok {K} (I : Incremental K) {s S t n} (ok : BaseStore.Rep I s S t n)
    (p : Point) (fresh : p ∉ S) :
    let z := s.add I p
    z.ret.Rep I (Insert.insert p S) t (n+1) ∧ z.time + z.ret.credit I ≤ s.credit I + (24*(I.factor+1))*logBudget (n+1) := by
  obtain ⟨set,clock,nd,cap,rep,_⟩ := ok
  have card := Finset.card_insert_of_notMem fresh
  obtain ⟨ins,pay⟩ := I.insert_ok rep p fresh
  obtain ⟨hit,seek⟩ := I.seekAt_ok ins s.time
  have next : (s.add I p).ret.contents = insert p S := by simp [BaseStore.add,BaseStore.contents,←set]
  have freshList : p ∉ s.inputs := fun h => fresh (set ▸ List.mem_toFinset.mpr h)
  refine ⟨⟨next,clock,List.nodup_cons.mpr ⟨freshList,nd⟩,by omega,ins,clock ▸ hit⟩,?_⟩
  have bank := searchBank_insert S.card _ _ (units_bound S s.time) (units_insert S p s.time)
  have use := Nat.mul_le_mul_left I.factor bank
  have lg := logBudget_mono (Nat.succ_le_succ cap)
  have up := Nat.mul_le_mul_left I.factor lg
  have pos : 1 ≤ logBudget (n+1) := Nat.le_add_right 1 _
  unfold BaseStore.credit
  rw [next,set,card]
  rw [card] at seek
  change (I.insert s.chain p).time+(I.seekAt (I.insert s.chain p).ret s.time).time+2+
    (I.potential (I.insert s.chain p).ret (Insert.insert p S)+I.factor*searchBank (S.card+1) (baseUnits (Insert.insert p S) s.time)) ≤ _
  nlinarith

end DCH.Kinetic
