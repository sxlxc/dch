module

public import DCH.Kinetic.LineMap

/-! Real-coordinate lookup of a public handle and stable indirection to
the address of its current epoch cell. A historical handle can survive a
change of degree, slot layout and local allocation order. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic

open Cslib.Algorithms.Lean

structure Indexed {D} (K H : Type) (A : Instance H D) (j : ℕ) (t : ℝ) where
  store : Loaded K H A j t
  index : LineMap.Table
  issued : List Address
  history : ℕ
  localCount : ℕ

structure Indexed.OK {K H D j t} {A : Instance H D} (P : Primary K) (s : Indexed K H A j t) : Prop where
  epoch : s.store.state.OK P s.localCount
  bound : s.localCount ≤ s.history
  distinct : s.issued.Nodup
  length : s.issued.length = s.history
  earlier : ∀ i ∈ s.issued, i < s.history
  size : s.index.size ≤ s.history
  allocated : ∀ i k, s.store.location i = some k → i ∈ s.issued ∧ k < s.store.state.directory.fresh
  named : ∀ i p, s.store.read i = some p → s.index.find? (toLex p) = some i
  visible : ∀ p, p ∈ s.store.state.layer.live P ↔ ∃ i, s.store.read i = some p

def Indexed.empty {K H D} (P : Primary K) (A : Instance H D) (j : ℕ) (t : ℝ) : Indexed K H A j t :=
  ⟨⟨EpochState.empty P A j t,fun _ => none⟩,∅,[],0,0⟩

theorem Indexed.empty_ok {K H D} (P : Primary K) (A : Instance H D) (j : ℕ) (t : ℝ) :
    (Indexed.empty P A j t).OK P := by
  refine ⟨(EpochState.empty_valid ..).1,le_rfl,List.nodup_nil,rfl,by simp [empty],le_rfl,
    by simp [empty],by simp [empty,Loaded.read],?_⟩
  intro p; change p ∈ (∅ : Finset Point) ↔ _
  simp [empty,Loaded.read]

theorem Indexed.survivors_le {K H D j t} {A : Instance H D} (P : Primary K) (s : Indexed K H A j t)
    (ok : s.OK P) : (s.store.state.layer.live P).card ≤ s.history := by
  have sub : s.store.state.layer.live P ⊆ (s.issued.filterMap s.store.read).toFinset := by
    intro p hp
    obtain ⟨i,read⟩ := (ok.visible p).1 hp
    rcases loc : s.store.location i with _ | k
    · simp [Loaded.read,loc] at read
    · exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨i,(ok.allocated i k loc).1,read⟩)
  exact (Finset.card_le_card sub).trans (((s.issued.filterMap s.store.read).toFinset_card_le).trans ((List.length_filterMap_le ..).trans_eq ok.length))

def Indexed.add {K H D j t} {A : Instance H D} (P : Primary K) (s : Indexed K H A j t) (a : Point) :
    TimeM ℕ (Option (Indexed K H A j t)) :=
  let z := s.store.state.insert P a
  match z.ret with
  | none => ⟨none,z.time+1⟩
  | some (v,k) =>
    let m := LineMap.write s.index a s.history
    ⟨some ⟨⟨v,Function.update s.store.location s.history (some k)⟩,m.ret,s.history::s.issued,
      s.history+1,s.localCount+1⟩,z.time+m.time+4⟩

theorem Indexed.add_ok {K H D j t} {A : Instance H D} (P : Primary K) (s : Indexed K H A j t) (ok : s.OK P)
    (a : Point) (fresh : a ∉ s.store.state.layer.live P) (large : 256 ≤ j) (room : s.localCount+1 ≤ 2^(j+1)) :
    let z := s.add P a
    ∃ v, z.ret = some v ∧ v.OK P ∧ v.history = s.history+1 ∧
      v.store.state.layer.live P = insert a (s.store.state.layer.live P) ∧
      z.time+v.store.state.credit P ≤ s.store.state.credit P +
        3000*(A.factor+P.factor+1)*j+2*logBudget s.history+6 := by
  obtain ⟨l,k,step,valid,live,_,cost⟩ := s.store.state.insert_ok P ok.epoch a fresh large room
  obtain ⟨id,allocation,lines⟩ := EpochState.handles_insert P step
  let m := LineMap.write s.index a s.history
  let v : Indexed K H A j t := ⟨⟨l,Function.update s.store.location s.history (some k)⟩,
    m.ret,s.history::s.issued,s.history+1,s.localCount+1⟩
  have read (i) : v.store.read i = if i=s.history then some a else s.store.read i := by
    by_cases eq : i = s.history
    · subst i; simp [v,Loaded.read,lines]
    · cases get : s.store.location i with
      | none => simp [v,Loaded.read,eq,get]
      | some old =>
        have before := (ok.allocated i old get).2
        have diff : old ≠ k := id ▸ before.ne
        simp [v,Loaded.read,eq,get,lines,diff]
  have bound := (LineMap.write_ok s.index a s.history).2
  have logle := Rebuild.logBudget_mono ok.size
  have notIssued : s.history ∉ s.issued := fun hh => (Nat.lt_irrefl _) (ok.earlier _ hh)
  have haveState : (s.add P a).ret = some v := by simp [Indexed.add,step,v,m]
  refine ⟨v,haveState,?_,rfl,live,?_⟩
  · refine ⟨valid,Nat.succ_le_succ ok.bound,List.nodup_cons.mpr ⟨notIssued,ok.distinct⟩,
      by simp [v,ok.length],?_,(LineMap.write_size ..).trans (Nat.succ_le_succ ok.size),?_,?_,?_⟩
    · intro i hh
      rcases List.mem_cons.mp hh with rfl|hi
      · exact Nat.lt_succ_self _
      · exact (ok.earlier _ hi).trans (Nat.lt_succ_self _)
    · intro i b get
      by_cases eq : i=s.history
      · subst i; simp [v] at get; subst b
        exact ⟨List.mem_cons_self,by rw [show v.store.state.directory.fresh = k+1 from allocation]; exact Nat.lt_succ_self _⟩
      · have old : s.store.location i = some b := by simpa [v,eq] using get
        have ⟨used,lt⟩ := ok.allocated _ _ old
        exact ⟨List.mem_cons_of_mem _ used,by change b < l.directory.fresh; rw [allocation,id]; exact Nat.lt_succ_of_lt lt⟩
    · intro i p hit
      change m.ret.find? (toLex p) = some i
      rw [read] at hit
      rw [show m.ret.find? (toLex p) = _ from LineMap.read_write s.index a p s.history]
      by_cases eq : i=s.history
      · rw [ite_eq_left eq] at hit
        obtain rfl := Option.some.inj hit
        simp [eq]
      · rw [ite_eq_right eq] at hit
        have diff : p ≠ a := fun same => fresh (same ▸ (ok.visible p).2 ⟨i,hit⟩)
        simp [diff,ok.named _ _ hit]
    · intro p
      rw [show v.store.state.layer.live P = _ from live,Finset.mem_insert,ok.visible]
      constructor
      · rintro (rfl|⟨i,hold⟩)
        · exact ⟨s.history,by rw [read,ite_eq_left rfl]⟩
        · have neq : i ≠ s.history := by
            intro eq; subst i
            cases ge : s.store.location s.history with
            | none => simp [Loaded.read,ge] at hold
            | some k => exact notIssued (ok.allocated _ _ ge).1
          exact ⟨i,by rw [read,ite_eq_right neq]; exact hold⟩
      · rintro ⟨i,hit⟩; rw [read] at hit
        split at hit
        · exact Or.inl (Option.some.inj hit).symm
        · exact Or.inr ⟨i,hit⟩
  · change (s.add P a).time + l.credit P ≤ _
    rw [Indexed.add,step]
    change (s.store.state.insert P a).time + (LineMap.write s.index a s.history).time + 4 + l.credit P ≤ _
    omega

end DCH.Kinetic
