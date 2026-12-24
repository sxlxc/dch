module

public import DCH.Kinetic.LayerForward

/-! The public query composes with insertion using exactly the same epoch
potential. Historical rank and primary terms do not change during a query. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic

open Tournament Rebuild

theorem scanBank_eq {K H D t h} {A : Instance H D} (P : Primary K) (s : Layer K A t h) (ok : s.OK P) (u : ℝ) :
    scanBank (s.family P) u = mass (fun k => (unseen (P.lines k) u).card) (rankData s.blocks.get s.ranks) := by
  classical
  let c := s.secondary.records
  let slots := s.ranks.flatten.toFinset
  let occupied := slots.filter (fun i => (c.get i).isSome)
  let f (i : Route h) := (unseen (P.lines (s.blocks.get i)) u).card
  have src (i : Route h) : i ∈ occupied ↔ (c.get i).isSome := by
    simp only [occupied,slots,Finset.mem_filter,List.mem_toFinset]
    exact ⟨And.right,fun hh => ⟨s.occupied_mem P ok ⟨i,hh⟩,hh⟩⟩
  have zero (i : Route h) (hi : i ∈ slots) (hn : i ∉ occupied) : f i = 0 := by
    have clear := (ok.answers i).vacant.1 (Option.not_isSome_iff_eq_none.mp (fun hh => hn ((src i).2 hh)))
    simp [f,clear,unseen]
  have nd := (List.nodup_append.mp ok.distinct).1
  change (∑ i : Occupied c, f i.val) = _
  rw [←Finset.sum_subtype occupied src f,Finset.sum_subset (Finset.filter_subset _ _) zero,List.sum_toFinset f nd]
  simp [mass,f,Function.comp_def]

theorem advance_credit {K H D t h} {A : Instance H D} (P : Primary K) (s : Layer K A t h) (ok : s.OK P)
    (u : ℝ) (hu : t ≤ u) (p d B : ℕ) (cap : s.ranks.flatten.length ≤ B) :
    let out := s.advance P ok u hu
    out.ret.1.OK P ∧ out.ret.1.live P = s.live P ∧ Minimum (s.live P) u out.ret.2 ∧
      out.time+out.ret.1.credit P p d B ≤ s.credit P p d B+(A.factor+1) := by
  obtain ⟨h₁,h₂⟩ := advance_valid P s ok u hu
  refine ⟨h₁,rfl,h₂,?_⟩
  have bound := (s.forward_correct P ok u hu B cap).2.2
  rw [scanBank_eq P s ok u,scanBank_eq P s ok t] at bound
  let z := s.forward P ok u hu
  let v := (s.advance P ok u hu).ret.1
  let bs := rankData s.blocks.get s.ranks
  let U := scanUnit A B h
  let W := joinUnit P p+issue P A h B
  let f (v : ℝ) (k : K) := (unseen (P.lines k) v).card
  change z.steps + (mass P.bank bs+W*reserve P.weight d bs+U*mass (f u) bs+
    storeCredit A (2*B) z.metadata z.secondary) ≤
    (mass P.bank bs+W*reserve P.weight d bs+U*mass (f t) bs+
    storeCredit A (2*B) s.secondary.metadata s.secondary.heap.data)+(A.factor+1)
  change z.steps + (storeCredit A (2*B) z.metadata z.secondary + U*mass (f u) bs) ≤
    (storeCredit A (2*B) s.secondary.metadata s.secondary.heap.data + U*mass (f t) bs)+(A.factor+1) at bound
  omega

end DCH.Kinetic
