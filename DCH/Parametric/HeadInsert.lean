module

public import DCH.Parametric.PhysicalCarry
public import DCH.Kinetic.MergerOptimal

/-! The physical outer hierarchy projects the proved epoch allocator and
owner table. The sole extra charge is the reporting of consumed root
chains. Promotion credits already provide a linear allowance per rank. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer

open Kinetic BlockState JoinDelete Merger Tournament Cslib.Algorithms.Lean
open scoped Classical

theorem physical_insert_sim {σ ops rep φ C H D j t} (hs : Spec (σ := σ) ops rep φ C) {A : Instance H D}
    (s : EpochState (Block rep) H A j t) (a : Point) (n : ℕ) (ok : s.OK (primary hs) n)
    (fresh : a ∉ s.layer.live (primary hs)) :
    let P := primary hs
    let leaf := (P.singleton a).ret
    let g := degree j
    let bs := rankData s.layer.blocks.get s.layer.ranks
    let events := (journal hs g 0 leaf bs).steps
    let out := (Head.project s).insert hs g a
    let ghost := s.insert P a
    out.ret = ghost.ret.map (fun (v,i) => Insertion.mk (Head.project v) i events) ∧
      out.time+18 ≤ ghost.time+18*pushMass g P.weight (fun ks => (group P ks).ret) leaf bs := by
  let P := primary hs
  let leaf := (P.singleton a).ret
  let bs := rankData s.layer.blocks.get s.layer.ranks
  let g := degree j
  let p := plan g s.layer.ranks
  let c := carry P g leaf bs
  let info := journal hs g 0 leaf bs
  have sep : Apart P (leaf::bs.flatten) := by
    refine List.pairwise_cons.mpr ⟨?_,ok.1.apart⟩
    intro z hz
    rw [show P.lines leaf = {a} from P.leaf_set a,Finset.disjoint_singleton_left]
    exact fun m => fresh ((mem_blockUnion ..).2 ⟨z,hz,m⟩)
  have wt : leaf.weight = 1 := P.leaf_weight a
  obtain ⟨same,_,charge,_⟩ := journal_ok hs g 0 leaf bs sep wt.ge ok.1.positive
  obtain ⟨sel,final,stream,work⟩ := readJournal_ok hs g 0 s.layer.blocks leaf s.layer.ranks
  obtain ⟨oldSel,oldFinal,oldWork⟩ := readCarry_spec P g s.layer.blocks leaf s.layer.ranks
  rw [sel] at work
  rw [oldSel] at oldWork
  rw [wt] at charge
  simp only [Nat.mul_one] at charge
  change info.work+18 ≤ c.time+18*pushMass g P.weight (fun ks => (group P ks).ret) leaf bs at charge
  dsimp only [P,g,bs,leaf,info,c] at same charge sel final stream work oldSel oldFinal oldWork
  cases pick : p.retired++s.layer.free with
  | nil =>
    dsimp only [p,g] at pick
    simp only [Head.insert,Head.project,EpochState.insert,insertLine,Layer.insert,sel,oldSel,
      pick,Option.map_none,true_and]
    omega
  | cons r rs =>
    dsimp only [p,g] at pick
    simp only [Head.insert,Head.project,EpochState.insert,insertLine,Layer.insert,sel,oldSel,
      pick,Option.map_some,final,stream,same,oldFinal,
      true_and]
    omega

/-- Shadow potential and the outer streaming reserve at this epoch. -/
def outerCredit {σ rep H D j t} {A : Instance H D} (P : Primary (Block (σ := σ) rep))
    (s : EpochState (Block rep) H A j t) :=
  s.credit P+18*reserve P.weight (rankBudget j) (rankData s.layer.blocks.get s.layer.ranks)

end DCH.Parametric.Outer
