module

public import DCH.Parametric.HeadInsert

/-! Successful epoch insertion returns ranked primary blocks and a
stable owner handle, with an amortized logarithmic budget including the
actual chain journal. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer

open Kinetic BlockState JoinDelete Merger Tournament Cslib.Algorithms.Lean Finset
open scoped Classical

theorem insert_geometry {σ ops rep φ C h} (hs : Spec (σ := σ) ops rep φ C) (s : Head rep h) (g : ℕ)
    (a : Point) (z : Insertion rep h) (distinct : (s.ranks.flatten++s.free).Nodup)
    (run : (s.insert hs g a).ret = some z) :
    let P := primary hs
    let x := (P.singleton a).ret
    let bs := rankData s.blocks.get s.ranks
    rankData z.head.blocks.get z.head.ranks = (carry P g x bs).buckets := by
  let P := primary hs
  let x := (P.singleton a).ret
  let bs := rankData s.blocks.get s.ranks
  have ⟨sel,entry,_,_⟩ := readJournal_ok hs g 0 s.blocks x s.ranks
  dsimp only [x,P] at sel entry
  cases eq : (plan g s.ranks).retired++s.free with
  | nil => simp [Head.insert,sel,eq] at run
  | cons r avail =>
    have phy := (finish_valid P g s.blocks x s.ranks s.free distinct r avail eq).1
    have final : ∀ (lev : ℕ) (x : Block rep) (bs : Buckets (Block rep)),
        (journal hs g lev x bs).final = (carry P g x bs).entry := by
      intro lev x bs
      induction bs generalizing x lev with
      | nil => rfl
      | cons q qs ih => simp only [journal,carry]; split <;> first | rfl | exact ih ..
    dsimp only [P,x] at phy
    simp only [Head.insert,sel,entry,eq,Option.some.injEq] at run
    subst z; exact (final 0 x bs) ▸ phy

theorem insert_budget {σ ops rep φ C H D j t} (hs : Spec (σ := σ) ops rep φ C) {A : Instance H D}
    (s : EpochState (Block rep) H A j t) (a : Point) (n : ℕ) (ok : s.OK (primary hs) n)
    (fresh : a ∉ s.layer.live (primary hs)) (large : 256 ≤ j) (cap : n+1 ≤ 2^(j+1)) :
    let P := primary hs
    let g := degree j
    let bs := rankData s.layer.blocks.get s.layer.ranks
    let x := (P.singleton a).ret
    let out := (Head.project s).insert hs g a
    ∃ (v : EpochState (Block rep) H A j t) (i : Address), out.ret = some ⟨Head.project v,i,(journal hs g 0 x bs).steps⟩ ∧ v.OK P (n+1) ∧
      v.layer.live P = Insert.insert a (s.layer.live P) ∧
      (∃ c, v.directory.cells i = some c ∧ c.line = a ∧ c.live = true) ∧
      out.time+outerCredit P v ≤ outerCredit P s + 3200*(A.factor+P.factor+1)*j := by
  let P := primary hs
  let g := degree j
  let bs := rankData s.layer.blocks.get s.layer.ranks
  let x := (P.singleton a).ret
  let d := rankBudget j
  let out := (Head.project s).insert hs g a
  obtain ⟨old,cost⟩ := physical_insert_sim hs s a n ok fresh
  obtain ⟨v,i,ran,after,live,handle,bound⟩ := s.insert_ok P ok a fresh large cap
  rw [ran] at old
  let z : Insertion rep _ := ⟨Head.project v,i,(journal hs g 0 x bs).steps⟩
  have done : out.ret = some z := old
  obtain ⟨_,_,_,_,fit⟩ := epoch_fit P s.layer ok.1 n ok.2.1 large cap a
  let buckets := (carry P g x bs).buckets
  have shape : rankData v.layer.blocks.get v.layer.ranks = buckets :=
    insert_geometry hs (Head.project s) g a z ok.1.distinct done
  have geom := carry_buckets P g x bs
  have bank := push_credit g P.weight (fun ks => (group P ks).ret) (group_weight P) d x bs (geom ▸ fit)
  rw [←geom,show P.weight x = 1 from P.leaf_weight a,Nat.mul_one] at bank
  have depth : d+1 ≤ 6*j := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (epoch_scales large).2.2.2.1
  refine ⟨v,i,done,after,live,handle,?_⟩
  change out.time+(v.credit P+18*reserve P.weight d _) ≤ (s.credit P+18*reserve P.weight d bs)+_
  rw [shape]
  change out.time+18 ≤ (s.insert P a).time+18*pushMass g P.weight (fun ks => (group P ks).ret) x bs at cost
  change _+reserve P.weight d buckets = _ at bank
  nlinarith

end DCH.Parametric.Outer
