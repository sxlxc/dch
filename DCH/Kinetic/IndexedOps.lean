module

public import DCH.Kinetic.Indexed

/-! Deletion and monotone queries through the real-key epoch interface.
Only deletion needs a dictionary search. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic

open Cslib.Algorithms.Lean

def Indexed.erase {K H D j t} {A : Instance H D} (P : Primary K) (s : Indexed K H A j t) (a : Point) :
    TimeM ℕ (Option (Indexed K H A j t)) :=
  let hit := LineMap.lookup s.index a
  match hit.ret.bind s.store.location with
  | none => ⟨none,hit.time+2⟩
  | some k =>
    let z := s.store.state.erase P k
    ⟨z.ret.map (fun v => {s with store := {s.store with state := v}}),hit.time+z.time+3⟩

theorem Indexed.erase_ok {K H D j t} {A : Instance H D} (P : Primary K) (s : Indexed K H A j t) (ok : s.OK P)
    (a : Point) (member : a ∈ s.store.state.layer.live P) (large : 256 ≤ j) (cap : s.localCount ≤ 2^(j+1))
    (mon : Monotone D) :
    let out := s.erase P a
    ∃ v, out.ret = some v ∧ v.OK P ∧ v.history = s.history ∧
      v.store.state.layer.live P = (s.store.state.layer.live P).erase a ∧
      out.time+v.store.state.credit P ≤ s.store.state.credit P +
        (500*(A.factor+P.factor+1))*(j+1) + A.factor*(D (2*blockCap j)+1) + 2*logBudget s.history+4 := by
  obtain ⟨i,hit⟩ := (ok.visible a).1 member
  have idx := ok.named i a hit
  obtain ⟨found,findCost⟩ := LineMap.lookup_ok s.index a
  have path := found.trans idx
  cases loc : s.store.location i with
  | none => simp [Loaded.read,loc] at hit
  | some k =>
    have exactRead : s.store.state.directory.lineAt k = some a := by simpa [Loaded.read,loc] using hit
    obtain ⟨c,cell,alive,line⟩ := Directory.live_of_read exactRead
    obtain ⟨new,step,vok,live,cost⟩ := s.store.state.erase_ok P ok.epoch mon k c cell alive large cap
    obtain ⟨fresh,raw⟩ := EpochState.handles_erase P step
    let v := {s with store := {s.store with state := new}}
    have read (l) : v.store.read l = if l=i then none else s.store.read l := by
      by_cases eq : l=i
      · subst l; simp [v,Loaded.read,loc,raw]
      · cases localId : s.store.location l with
        | none => simp [v,Loaded.read,localId]
        | some other =>
          have ne : other ≠ k := by
            rintro rfl
            have hold : s.store.read l = some a := by simp [Loaded.read,localId,exactRead]
            exact eq (Option.some.inj ((ok.named l a hold).symm.trans idx))
          simp [v,Loaded.read,localId,raw,ne,eq]
    have run : (Indexed.erase P s a).ret = some v := by simp [Indexed.erase,loc,path,step,v]
    refine ⟨v,run,?_,rfl,line ▸ live,?_⟩
    · refine ⟨vok,ok.bound,ok.distinct,ok.length,ok.earlier,ok.size,?_,?_,?_⟩
      · intro l b get; have proper := ok.allocated l b get
        exact ⟨proper.1,fresh ▸ proper.2⟩
      · intro l p res; rw [read] at res
        split at res
        · contradiction
        · exact ok.named l p res
      · intro p
        rw [show v.store.state.layer.live P = _ from live,line,Finset.mem_erase,ok.visible]
        constructor
        · rintro ⟨ne,old,src⟩
          have other : old ≠ i := by rintro rfl; exact ne (Option.some.inj (src.symm.trans hit))
          exact ⟨old,by rw [read,ite_eq_right other]; exact src⟩
        · rintro ⟨old,ret⟩; rw [read] at ret
          split at ret
          next => contradiction
          next other =>
            exact ⟨fun he => other (Option.some.inj ((ok.named old a (he ▸ ret)).symm.trans idx)),old,ret⟩
    · have le := Rebuild.logBudget_mono ok.size
      change (s.erase P a).time + new.credit P ≤ _
      rw [Indexed.erase,path]; simp only [Option.bind_some,loc]
      omega

def Indexed.query {K H D j t} {A : Instance H D} (P : Primary K) (s : Indexed K H A j t) (ok : s.OK P)
    (u : ℝ) (later : t ≤ u) : TimeM ℕ (Indexed K H A j u × Option Point) :=
  let z := s.store.state.query P ok.epoch u later
  ⟨(⟨⟨z.ret.1,s.store.location⟩,s.index,s.issued,s.history,s.localCount⟩,z.ret.2),z.time⟩

theorem Indexed.query_ok {K H D j t} {A : Instance H D} (P : Primary K) (s : Indexed K H A j t) (ok : s.OK P)
    (u : ℝ) (later : t ≤ u) (large : 256 ≤ j) (cap : s.localCount ≤ 2^(j+1)) :
    let z := s.query P ok u later
    z.ret.1.OK P ∧ z.ret.1.history = s.history ∧ z.ret.1.store.state.layer.live P = s.store.state.layer.live P ∧
      Minimum (s.store.state.layer.live P) u z.ret.2 ∧
      z.time+z.ret.1.store.state.credit P ≤ s.store.state.credit P + A.factor+1 := by
  obtain ⟨vok,live,minim,cost⟩ := s.store.state.query_ok P ok.epoch u later large cap
  exact ⟨⟨vok,ok.bound,ok.distinct,ok.length,ok.earlier,ok.size,ok.allocated,ok.named,ok.visible⟩,
    rfl,live,minim,by simpa only [Indexed.query,Nat.add_assoc] using cost⟩

end DCH.Kinetic
