module

public import DCH.Kinetic.EpochPublic

/-! Deletion by stable handle and monotone queries at the epoch's public
entry points, including full preservation of history and owner fields. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic

open Rebuild Tournament Cslib.Algorithms.Lean

def EpochState.erase {K H D j t} {A : Instance H D} (P : Primary K) (s : EpochState K H A j t) (i : Address) :
    TimeM ℕ (Option (EpochState K H A j t)) :=
  let z := deleteHandle P s.layer s.directory i
  ⟨z.ret.map (fun (layer,dir) => ⟨layer,dir⟩),z.time⟩

theorem weight_le_history {K H D t h} {A : Instance H D} (P : Primary K) (s : Layer K A t h) (ok : s.OK P)
    (g n : ℕ) (hist : EpochHistory P g n s) (r : Route h) : P.weight (s.blocks.get r) ≤ n := by
  by_cases has : r ∈ s.ranks.flatten
  · rw [←hist.2]
    unfold mass
    apply List.single_le_sum (fun k _ => Nat.zero_le k)
    apply List.mem_map_of_mem
    rw [flatten_rank]; exact List.mem_map_of_mem has
  · simp [ok.unused _ has,P.empty_weight]

theorem EpochState.erase_ok {K H D j t} {A : Instance H D} (P : Primary K) (s : EpochState K H A j t)
    {n} (ok : s.OK P n) (mon : Monotone D) (i : Address) (c : Cell (epochHeight j))
    (valid : s.directory.cells i = some c) (alive : c.live = true) (large : 256 ≤ j) (cap : n ≤ 2^(j+1)) :
    let out := s.erase P i
    ∃ v, out.ret = some v ∧ v.OK P n ∧ v.layer.live P = (s.layer.live P).erase c.line ∧
      out.time+v.credit P ≤ s.credit P + (500*(A.factor+P.factor+1))*(j+1) + A.factor*(D (2*blockCap j)+1) := by
  let B := blockCap j
  let h := epochHeight j
  let l := s.layer
  have capSlots : l.ranks.flatten.length ≤ B := by
    rw [List.length_flatten,show l.ranks.map List.length = _ from ok.2.1.1]; exact (epoch_blocks large cap).1
  have mem := (ok.2.2.points c.slot c.line).2 ⟨i,c,valid,rfl,alive,rfl⟩
  let z := l.eraseAt P c.slot c.line
  obtain ⟨v,tab,hit,vOK,live,dir,work⟩ := deleteHandle_ok P l ok.1 s.directory ok.2.2 mon i c valid alive
    (degreeLog j) (rankBudget j) B capSlots
  have hit' : (deleteHandle P l s.directory i).ret = some (z.ret,s.directory.kill i) := by
    simp [deleteHandle,valid,alive,z]
  have eq := Prod.mk.inj (Option.some.inj (hit.symm.trans hit'))
  obtain ⟨rfl,rfl⟩ := eq
  have weights := (eraseAt_correct P l ok.1 mon c.slot c.line mem B capSlots).2.2.1
  change ∀ j, P.weight (z.ret.blocks.get j) = P.weight (l.blocks.get j) at weights
  let state : EpochState K H A j t := ⟨z.ret,s.directory.kill i⟩
  have hist : EpochHistory P (degree j) n z.ret := by
    refine ⟨ok.2.1.1,?_⟩
    change mass P.weight (rankData z.ret.blocks.get l.ranks) = n
    have hw : mass P.weight (rankData l.blocks.get l.ranks) = n := ok.2.1.2
    simpa only [mass,flatten_rank,List.map_map,Function.comp_def,weights] using hw
  refine ⟨state,by simp [EpochState.erase,hit',l,state],⟨vOK,hist,dir⟩,live,?_⟩
  have saved := rank_reserve_congr P.weight z.ret.blocks.get l.blocks.get weights l.ranks (rankBudget j)
  have weight := weight_le_history P l ok.1 _ n ok.2.1 c.slot
  have lg : logBudget (P.weight (l.blocks.get c.slot)) ≤ j+3 := by
    have hm := weight.trans cap
    have p : P.weight (l.blocks.get c.slot)+1 ≤ 2^(j+2) := by
      have hh : 0 < (2:ℕ)^(j+1) := pow_pos (by decide) _
      rw [pow_succ]; omega
    have := Nat.clog_le_of_le_pow p
    unfold logBudget; omega
  obtain ⟨_,ht,hl,_,_⟩ := epoch_scales large
  have dep : degreeLog j ≤ j := (Nat.sub_le ..).trans (Nat.log_le_self _ _)
  change h ≤ 4*(degreeLog j+1) at ht
  change logBudget (2*B) ≤ 8*(degreeLog j+1) at hl
  have hF := Nat.mul_le_mul_left (2*P.factor) lg
  have hA := Nat.mul_le_mul_left A.factor hl
  change (deleteHandle P l s.directory i).time + z.ret.credit P (degreeLog j) (rankBudget j) B ≤
    l.credit P (degreeLog j) (rankBudget j) B+2*P.factor*logBudget (P.weight (l.blocks.get c.slot))+
    13*storeCharge A (2*B)+14*h+11+A.factor*(D (2*B)+1) at work
  change (deleteHandle P l s.directory i).time+(z.ret.credit P _ _ B+handleUnit h*
    reserve P.weight (rankBudget j) (rankData z.ret.blocks.get l.ranks)) ≤
    (l.credit P _ _ B+handleUnit h*reserve P.weight (rankBudget j) (rankData l.blocks.get l.ranks))+
      (500*(A.factor+P.factor+1))*(j+1)+A.factor*(D (2*B)+1)
  rw [saved]; unfold storeCharge at work
  nlinarith [Nat.mul_le_mul_left A.factor dep]

def EpochState.query {K H D j t} {A : Instance H D} (P : Primary K) (s : EpochState K H A j t) {n}
    (ok : s.OK P n) (u : ℝ) (hu : t ≤ u) : TimeM ℕ (EpochState K H A j u × Option Point) :=
  let z := s.layer.advance P ok.1 u hu
  ⟨(⟨z.ret.1,s.directory⟩,z.ret.2),z.time⟩

theorem EpochState.query_ok {K H D j t} {A : Instance H D} (P : Primary K) (s : EpochState K H A j t)
    {n} (ok : s.OK P n) (u : ℝ) (hu : t ≤ u) (large : 256 ≤ j) (cap : n ≤ 2^(j+1)) :
    let out := s.query P ok u hu
    out.ret.1.OK P n ∧ out.ret.1.layer.live P = s.layer.live P ∧ Minimum (s.layer.live P) u out.ret.2 ∧
      out.time+out.ret.1.credit P ≤ s.credit P+(A.factor+1) := by
  let B := blockCap j
  have hs : s.layer.ranks.flatten.length ≤ B := by
    rw [List.length_flatten,ok.2.1.1]; exact (epoch_blocks large cap).1
  obtain ⟨v,keep,answer,pay⟩ := advance_credit P s.layer ok.1 u hu (degreeLog j) (rankBudget j) B hs
  refine ⟨⟨v,ok.2.1,ok.2.2⟩,keep,answer,?_⟩
  let z := s.layer.advance P ok.1 u hu
  let bank := handleUnit (epochHeight j)*reserve P.weight (rankBudget j) (rankData s.layer.blocks.get s.layer.ranks)
  change z.time+(z.ret.1.credit P (degreeLog j) (rankBudget j) B+bank) ≤
    (s.layer.credit P (degreeLog j) (rankBudget j) B+bank)+(A.factor+1)
  change z.time+z.ret.1.credit P (degreeLog j) (rankBudget j) B ≤ _ at pay
  omega

end DCH.Kinetic
