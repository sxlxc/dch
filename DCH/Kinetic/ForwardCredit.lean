module

public import DCH.Kinetic.ScanCredit

/-! The amortized time of every physical forward query, with the same
state potential that will be charged when blocks are born or retired. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic

open Rebuild Envelope Tournament

def scanBank {ι : Type} [Fintype ι] (blocks : ι → Finset Point) (t : ℝ) :=
  ∑ i, (unseen (blocks i) t).card

def scanUnit {H D} (A : Instance H D) (B h : ℕ) := 19*h+38+9*storeCharge A (2*B)

theorem forwardData_edits {ι H D h} [Fintype ι] (A : Instance H D) (slots : Slots ι h)
    {blocks : ι → Finset Point} {t u} (Q : Queue blocks t) (hu : t ≤ u)
    (prev : ∀ i, ∀ p ∈ upperVertices (blocks i), Previous (blocks i) p)
    (s : Secondary Point) (x : Engine H h) (valid : EngineRep A slots Q.answers s x) :
    let r := forwardData A slots Q hu prev s x valid
    let keys := r.handles.filterMap slots.owner
    keys.Nodup ∧ (∀ i, i ∈ keys ↔ (Q.answers i).expires ≤ ↑u) ∧
      r.handles.length = keys.length ∧
      r.hops = (keys.map (fun i => (walk (prev i) (Q.answers i) u hu).arrivals.length)).sum := by
  let P := physicalQueue slots Q x.records valid.2.2.1
  have pe : P = Q := by
    have he : P.answers = Q.answers := funext (fun i => getAnswer_eq slots Q.answers x.records valid.2.2.1 i)
    cases Q; simp_all [P,physicalQueue]
  let new := ForwardAnswer P hu prev
  let ev := register slots (fun i => (new i).expires) x.events valid.1 u (fun i => (new i).later)
  have src : ∀ r, read x.events r = slots.atSlot (fun i => (P.answers i).expires) r := by simpa [pe] using valid.2.1
  obtain ⟨_,nd,mem,_,_,len⟩ := register_spec slots (fun i => (P.answers i).expires) (fun i => (new i).expires)
    x.events valid.1 u (fun i => (new i).later) src (fun i hi => congrArg Prod.snd (forward_keep P hu prev i hi))
  refine ⟨nd,?_,len,?_⟩
  · change ∀ i, i ∈ ev.popped.filterMap slots.owner ↔ (Q.answers i).expires ≤ ↑u
    rw [←pe]; exact mem
  · change ((ev.popped.filterMap slots.owner).map (fun i => (walk (prev i) (P.answers i) u hu).arrivals.length)).sum =
      ((ev.popped.filterMap slots.owner).map (fun i => (walk (prev i) (Q.answers i) u hu).arrivals.length)).sum
    congr 2; rw [pe]

theorem forward_amortized {ι H D h} [Fintype ι] [DecidableEq ι] (A : Instance H D) (slots : Slots ι h)
    {blocks : ι → Finset Point} (apart : Pairwise (fun i j => Disjoint (blocks i) (blocks j)))
    {t u} (Q : Queue blocks t) (hu : t ≤ u)
    (prev : ∀ i, ∀ p ∈ upperVertices (blocks i), Previous (blocks i) p)
    (s : Secondary Point) (x : Engine H h) (valid : EngineRep A slots Q.answers s x)
    (B : ℕ) (bound : Fintype.card ι ≤ B) :
    let r := forwardData A slots Q hu prev s x valid
    r.steps + (storeCredit A (2*B) r.metadata r.secondary + scanUnit A B h * scanBank blocks u) ≤
      (storeCredit A (2*B) s x.secondary + scanUnit A B h * scanBank blocks t) + (A.factor+1) := by
  let r := forwardData A slots Q hu prev s x valid
  let ks := r.handles.filterMap slots.owner
  let hops (i : ι) := (walk (prev i) (Q.answers i) u hu).arrivals.length
  have raw := (forwardData_ok A slots apart Q hu prev s x valid B bound).2.2
  obtain ⟨nd,hm,len,hpaid⟩ := forwardData_edits A slots Q hu prev s x valid
  change r.hops = (ks.map hops).sum at hpaid
  have hk : ks.length ≤ r.hops := by
    rw [hpaid]
    simpa using List.sum_le_sum (l := ks) (f := fun _ => 1) (g := hops)
      (fun i hi => expired_hop (prev i) (Q.answers i) hu ((hm i).1 hi))
  have hopsSum : r.hops ≤ ∑ i, hops i := by
    rw [hpaid,←List.sum_toFinset hops nd]
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hbank : r.hops + scanBank blocks u ≤ scanBank blocks t := by
    have paid := Finset.sum_le_sum (s := Finset.univ) (fun i _ => walk_credit (prev i) (Q.answers i) hu)
    simp only [Finset.sum_add_distrib] at paid
    change (∑ i, hops i) + scanBank blocks u ≤ scanBank blocks t at paid
    omega
  have hl : r.handles.length ≤ r.hops := len.trans_le hk
  have charge := Nat.mul_le_mul_left (19*h+22+9*storeCharge A (2*B)) hl
  have use := Nat.mul_le_mul_left (scanUnit A B h) hbank
  change r.steps + storeCredit A (2*B) r.metadata r.secondary ≤ storeCredit A (2*B) s x.secondary +
    1+A.factor+(19*h+22+9*storeCharge A (2*B))*r.handles.length+16*r.hops at raw
  change r.steps + (storeCredit A (2*B) r.metadata r.secondary + scanUnit A B h*scanBank blocks u) ≤ _
  rw [Nat.mul_add] at use
  unfold scanUnit at *
  nlinarith

end DCH.Kinetic
