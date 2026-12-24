module

public import DCH.Kinetic.Forward

/-! Preservation and amortized cost of the physical forward operation. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic

open Rebuild Envelope Tournament Cslib.Algorithms.Lean

theorem forwardData_ok {ι H D h} [Fintype ι] [DecidableEq ι] (A : Instance H D) (slots : Slots ι h)
    {blocks : ι → Finset Point} (apart : Pairwise (fun i j => Disjoint (blocks i) (blocks j)))
    {t u} (Q : Queue blocks t) (hu : t ≤ u)
    (prev : ∀ i, ∀ p ∈ upperVertices (blocks i), Previous (blocks i) p)
    (s : Secondary Point) (x : Engine H h) (valid : EngineRep A slots Q.answers s x)
    (B : ℕ) (bound : Fintype.card ι ≤ B) :
    let r := forwardData A slots Q hu prev s x valid
    EngineRep A slots (ForwardAnswer Q hu prev) r.metadata r.toEngine ∧
      Minimum (Finset.univ.biUnion blocks) u r.answer ∧
      r.steps + storeCredit A (2*B) r.metadata r.secondary ≤ storeCredit A (2*B) s x.secondary +
        1+A.factor+(19*h+22+9*storeCharge A (2*B))*r.handles.length+16*r.hops := by
  let P := physicalQueue slots Q x.records valid.2.2.1
  have pe : P = Q := by
    have he : P.answers = Q.answers := funext (fun i => getAnswer_eq slots Q.answers x.records valid.2.2.1 i)
    cases Q; simp_all [P,physicalQueue]
  let old (i : ι) := (P.answers i).expires
  let new := ForwardAnswer P hu prev
  let ev := register slots (fun i => (new i).expires) x.events valid.1 u (fun i => (new i).later)
  let ks := ev.popped.filterMap slots.owner
  let fresh := slots.payload (fun i => record (new i))
  let cache := x.records.install fresh ev.popped
  let st : Store A (some t) s := ⟨x.secondary,valid.2.2.2.1⟩
  let ns := (refresh (fun i => (P.answers i).line) (fun i => (new i).line) s ks).after
  let edited := refreshData (fun i => (P.answers i).line) (fun i => (new i).line) st ks
  let ans := A.query edited.ret.data u
  have src : ∀ r, read x.events r = slots.atSlot old r := by simpa [old,pe] using valid.2.1
  have srcCache : ∀ r, x.records.get r = slots.payload (fun i => record (P.answers i)) r := by simpa [pe] using valid.2.2.1
  have pact : s.active = Finset.univ.image (fun i => (P.answers i).line) := by simpa [pe] using valid.2.2.2.2.1
  obtain ⟨ve,nd,mem,expired,ce,cl⟩ := register_spec slots old (fun i => (new i).expires)
    x.events valid.1 u (fun i => (new i).later) src (fun i hi => congrArg Prod.snd (forward_keep P hu prev i hi))
  have recOK (r : Route h) : cache.ret.get r = fresh r := by
    rw [(x.records.install_spec fresh ev.popped).1]
    split
    · rfl
    next hr =>
      have he : ¬read x.events r ≤ ↑u := fun e => hr ((register_routes ..).2 e)
      rw [src] at he
      rw [srcCache]
      cases ho : slots.owner r with
      | none => simp [fresh,Slots.payload,ho]
      | some i =>
        have hbefore : ↑u < old i := lt_of_not_ge (by simpa [Slots.atSlot,ho] using he)
        simp [fresh,Slots.payload,ho,forward_keep P hu prev i hbefore,new]
  obtain ⟨ha,live,_,_⟩ := refreshed_minimum_keys blocks apart P hu prev s pact valid.2.2.2.2.2 ks nd mem
  obtain ⟨ar,am,ac⟩ := queryData_keys A blocks apart P hu prev st pact valid.2.2.2.2.2 B bound ks nd mem
  have enh : EngineRep A slots new ns ⟨ev.after,cache.ret,ans.ret.1⟩ :=
    ⟨ve,expired,recOK,ar,ha,live⟩
  refine ⟨?_,am,?_⟩
  · change EngineRep A slots (ForwardAnswer Q hu prev) ns ⟨ev.after,cache.ret,ans.ret.1⟩
    rw [←pe]; exact enh
  · let hops := (ks.map (fun i => (walk (prev i) (P.answers i) u hu).arrivals.length)).sum
    change ev.steps+cache.time+edited.time+ans.time+(6*h+16)*ks.length+16*hops+
      storeCredit A (2*B) ns ans.ret.1 ≤ _ + 1+A.factor+_ *ev.popped.length+16*hops
    change edited.time+ans.time+storeCredit A (2*B) ns ans.ret.1 ≤
      storeCredit A (2*B) s x.secondary+(9*storeCharge A (2*B)+2)*ks.length+A.factor at ac
    have cc : cache.time = (3*h+1)*ev.popped.length := (x.records.install_spec ..).2
    change ev.steps = (10*h+3)*ks.length+1 at ce
    change ev.popped.length = ks.length at cl
    rw [ce,cc,cl]
    nlinarith

end DCH.Kinetic
