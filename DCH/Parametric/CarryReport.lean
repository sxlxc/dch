module

public import DCH.Parametric.BlockReport
public import DCH.Kinetic.CarryCost
public import DCH.IntervalTree.WitnessTrace

/-! A multiway carry publishes its entering block, each retired block
and the newly joined block at each successive rank. These are actual
root-chain enumerations from the primary stores. -/

@[expose] public section
noncomputable section

namespace DCH.Parametric.Outer

open Kinetic BlockState JoinDelete Merger Cslib.Algorithms.Lean Finset
open scoped Classical

abbrev Block {σ} (rep : σ → Inputs → LocatorTable → Prop) := BlockState.Store rep

structure Birth {σ} (rep : σ → Inputs → LocatorTable → Prop) where
  rank : ℕ
  inputs : List (Block rep)
  retired : List (List Point)
  output : Block rep
  chain : List Point

def streams {σ rep} : List (Block (σ := σ) rep) → TimeM ℕ (List (List Point))
  | [] => ⟨[],1⟩
  | k::ks =>
    let one := envelopeStream k
    let rest := streams ks
    ⟨one.ret::rest.ret,one.time+rest.time+1⟩

theorem streams_ok {σ rep} (ks : List (Block (σ := σ) rep)) :
    (streams ks).ret = ks.map (fun k => UpperChain k.lines) ∧
      (streams ks).time ≤ 6*massOf BlockState.Store.weight ks+2*ks.length+1 := by
  induction ks with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons k ks ih =>
    obtain ⟨out,work⟩ := envelope_ok k
    refine ⟨by simp [streams,out,ih.1],?_⟩
    change (envelopeStream k).time+(streams ks).time+1 ≤ _
    simp only [massOf,List.map_cons,List.sum_cons,List.length_cons]
    have cost := ih.2
    unfold massOf at cost
    omega

structure Carried {σ} (rep : σ → Inputs → LocatorTable → Prop) where
  final : Block rep
  steps : List (Birth rep)
  work : ℕ

def journal {σ ops rep φ C} (hs : Spec (σ := σ) ops rep φ C) (g rank : ℕ) (seed : Block rep) :
    Buckets (Block rep) → Carried rep
  | [] => ⟨seed,[],1⟩
  | q::qs =>
    if q.length+1 < g then ⟨seed,[],q.length+2⟩ else
      let src := seed::q
      let z := group (primary hs) src
      let before := streams src
      let after_ := envelopeStream z.ret
      let tail := journal hs g (rank+1) z.ret qs
      ⟨tail.final,⟨rank+1,src,before.ret,z.ret,after_.ret⟩::tail.steps,
        z.time+tail.work+before.time+after_.time+2*q.length+4⟩

def Birth.selected {σ rep} (z : Birth (σ := σ) rep) := (z.inputs.map BlockState.Store.lines).toFinset

def Birth.moving {σ rep} (z : Birth (σ := σ) rep) := z.selected.erase ∅

theorem Birth.movingUnion {σ rep} (z : Birth (σ := σ) rep) :
    z.moving.biUnion id = z.selected.biUnion id := by
  ext p; simp only [moving,mem_biUnion,mem_erase,id_eq]
  constructor
  · rintro ⟨b,⟨_,hb⟩,m⟩; exact ⟨b,hb,m⟩
  · rintro ⟨b,hb,m⟩; exact ⟨b,⟨Finset.nonempty_iff_ne_empty.mp ⟨p,m⟩,hb⟩,m⟩

def Birth.change {σ rep} (z : Birth (σ := σ) rep) : IntervalTree.Ledger.Change := .join z.moving z.rank

def Birth.Valid {σ ops rep φ C} (hs : Spec (σ := σ) ops rep φ C) (z : Birth rep) : Prop :=
  z.output = (group (primary hs) z.inputs).ret ∧ Apart (primary hs) z.inputs ∧
    z.retired = z.inputs.map (fun k => UpperChain k.lines) ∧ z.chain = UpperChain z.output.lines ∧
      z.output.lines = z.selected.biUnion id

theorem selected_union {σ ops rep φ C} (hs : Spec (σ := σ) ops rep φ C) (ks : List (Block rep)) :
    ((ks.map BlockState.Store.lines).toFinset).biUnion id = blockUnion (primary hs) ks := by
  ext p
  simp [mem_blockUnion,primary]

theorem union_separate {K} (P : Primary K) (ks rest : List K) (ok : Apart P (ks++rest)) :
    Apart P ((group P ks).ret::rest) := by
  obtain ⟨left,right,cross⟩ := List.pairwise_append.mp ok
  refine List.pairwise_cons.mpr ⟨?_,right⟩
  intro k hk
  rw [group_union P ks left]
  apply disjoint_left.mpr
  intro p hp mem
  obtain ⟨b,hb,hp⟩ := (mem_blockUnion ..).mp hp
  exact disjoint_left.mp (cross b hb k hk) hp mem

theorem journal_ok {σ ops rep φ C} (hs : Spec (σ := σ) ops rep φ C) (g rank : ℕ) (x : Block rep)
    (bs : Buckets (Block rep)) (apart : Apart (primary hs) (x::bs.flatten))
    (positive : 1 ≤ x.weight) (stored : ∀ k ∈ bs.flatten, 1 ≤ k.weight) :
    let P := primary hs
    let z := journal hs g rank x bs
    let carried := carry P g x bs
    z.final = carried.entry ∧ (∀ b ∈ z.steps, b.Valid hs) ∧
      z.work + 18*x.weight ≤ carried.time + 18*pushMass g P.weight (fun ks => (group P ks).ret) x bs ∧
      z.steps.map Birth.rank = List.range' (rank+1) z.steps.length := by
  let P := primary hs
  induction bs generalizing rank x with
  | nil => simp [journal,carry,pushMass,primary]
  | cons q qs ih =>
    by_cases stop : q.length+1 < g
    · simp [journal,carry,pushMass,stop,primary]
    · let src := x::q
      let next := (group P src).ret
      have wt : next.weight = massOf BlockState.Store.weight src := group_weight P src
      have data : Apart P (src++qs.flatten) := apart
      have srcOK := (List.pairwise_append.mp data).1
      have pos : 1 ≤ next.weight := by
        change next.weight = x.weight+massOf BlockState.Store.weight q at wt
        omega
      have non (b) (hb : b ∈ qs.flatten) := stored b (by simp [hb])
      obtain ⟨out,valid,bound,ranks⟩ := ih (rank+1) next (union_separate P src qs.flatten data) pos non
      let z := journal hs g (rank+1) next qs
      let fresh : Birth rep := ⟨rank+1,src,(streams src).ret,next,(envelopeStream next).ret⟩
      have good : fresh.Valid hs :=
        ⟨rfl,srcOK,(streams_ok src).1,(envelope_ok next).1,(group_union P src srcOK).trans (selected_union hs src).symm⟩
      have len : src.length ≤ next.weight := by
        rw [wt]
        simpa [massOf] using List.sum_le_sum (l := src) (f := fun _ => 1) (g := BlockState.Store.weight)
          (fun a ha => (List.mem_cons.mp ha).elim (fun e => e ▸ positive) (fun hm => stored a (by simp [hm])))
      simp only [journal,carry,stop,ite_false,pushMass,List.length_cons]
      refine ⟨out,?_,?_,?_⟩
      · intro a ha; exact (List.mem_cons.mp ha).elim (fun e => e ▸ good) (valid a)
      · have old := (streams_ok src).2
        have newWork := (envelope_ok next).2
        change (journal hs g (rank+1) next qs).work + 18*next.weight ≤ (carry P g next qs).time +
          18*pushMass g P.weight (fun ks => (group P ks).ret) next qs at bound
        change _ ≤ (group P src).time + (carry P g next qs).time + 2*q.length+2 +
          18*(x.weight+pushMass g P.weight (fun ks => (group P ks).ret) next qs)
        change (group P src).time + (journal hs g (rank+1) next qs).work+(streams src).time+
          (envelopeStream next).time+2*q.length+4+18*x.weight ≤ _
        -- The participating old roots and their union have the same mass.
        -- Their enumeration is paid at the promotion, once for this rank.
        omega
      · simpa [List.range'] using congrArg (List.cons (rank+1)) ranks

end DCH.Parametric.Outer
