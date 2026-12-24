module

public import DCH.Parametric.CatalogOrigin
public import DCH.Parametric.PopulationTrace

/-! A single epoch potential pays for physical old/new hull scans,
chunk slot updates and output-sensitive repairs. A line hidden by a new
block needs at most one paid resurfacing during that block's lifetime. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog

open Kinetic BlockState Tournament ChainTree Cslib.Algorithms.Lean
open scoped Classical

def invisible {σ rep} (b : Block (σ := σ) rep) := hidden b.lines

def credit {σ rep H D j t} {A : Instance H D} (P : Primary (Block (σ := σ) rep))
    (s : EpochState (Block rep) H A j t) :=
  let bs := rankData s.layer.blocks.get s.layer.ranks
  7*outerCredit P s + 72*reserve P.weight (rankBudget j) bs + 32*mass invisible bs

theorem hidden_after_carry {σ ops rep φ C} (hs : Merger.Spec (σ := σ) ops rep φ C)
    (g : ℕ) (x : Block rep) (bs : Buckets (Block rep)) :
    let P := BlockState.primary hs
    mass invisible (carry P g x bs).buckets ≤ mass invisible bs+
      pushMass g P.weight (fun ks => (group P ks).ret) x bs := by
  let P := BlockState.primary hs
  let z := carry P g x bs
  obtain ⟨rest,old,new_⟩ := carry_partition P g x bs
  have sz : invisible z.entry ≤ z.entry.weight := (Nat.sub_le ..).trans z.entry.fit
  have out := carry_coverage P g x bs
  change z.entry.weight ≤ _ at out
  change mass invisible (carry P g x bs).buckets ≤ mass invisible bs+_
  simp only [mass,old,new_,List.map_cons,List.sum_cons,List.map_append,List.sum_append]
  change invisible z.entry+_ ≤ (_+_)+pushMass g P.weight (fun ks => (group P ks).ret) x bs
  omega

def issueBank {σ rep H D j t} {A : Instance H D} (P : Primary (Block (σ := σ) rep)) (h : ℕ)
    (s : EpochState (Block rep) H A j t) :=
  let bs := rankData s.layer.blocks.get s.layer.ranks
  h*bs.flatten.length + 2*reserve P.weight (rankBudget j) bs + mass invisible bs

def Added.issues {σ rep h} (z : Added (σ := σ) rep h) := z.singleton.born.length+issued z.joins

def Removed.issues {σ rep h} (z : Removed (σ := σ) rep h) := (z.patch.map (fun p => p.born.length)).getD 0

/-- Full enumerations, named chunk births and cache publication are
included in the epoch insertion budget. -/
theorem add_budget {σ ops rep φ C H D j t} (hs : Merger.Spec (σ := σ) ops rep φ C) {A : Instance H D}
    (s : EpochState (Block rep) H A j t) (c : Cache Tree (epochHeight j)) (base h : ℕ)
    (catalog : (Store.mk (Head.project s) c base).Valid h) (pos : 0<h) (n : ℕ) (ok : s.OK (primary hs) n)
    (p : Point) (fresh : p ∉ s.layer.live (primary hs)) (large : 256 ≤ j) (room : n+1≤2^(j+1)) :
    let P := primary hs
    let z := (Store.mk (Head.project s) c base).add hs (degree j) h p
    ∃ (v : EpochState (Block rep) H A j t) (res : Added rep (epochHeight j)),
      z.ret=some res ∧ res.store.head=Head.project v ∧ v.OK P (n+1) ∧ v.layer.live P=Insert.insert p (s.layer.live P) ∧
      res.store.Valid h ∧ res.joins.Forall₂ (Matched h) res.primary.births ∧
      res.primary.head=Head.project v ∧ ((Head.project s).insert hs (degree j) p).ret = some res.primary ∧
      (∃ cell, v.directory.cells res.primary.address=some cell ∧ cell.line=p ∧ cell.live=true) ∧
      res.issues*h+issueBank P h v ≤ issueBank P h s+2*h+2*(rankBudget j+1) ∧
      z.time+credit P v ≤ credit P s + 24000*(A.factor+P.factor+1)*j := by
  let P := primary hs
  let data := rankData s.layer.blocks.get s.layer.ranks
  let g := degree j
  let d := rankBudget j
  let x := (P.singleton p).ret
  let out := (Head.project s).insert hs g p
  let state := Store.mk (Head.project s) c base
  let z := state.add hs g h p
  obtain ⟨v,i,run,good,live,lookup,core⟩ := insert_budget hs s p n ok fresh large room
  let ins : Insertion rep _ := ⟨Head.project v,i,(journal hs g 0 x data).steps⟩
  have ran : out.ret=some ins := run
  have stored (i) (mem : i ∈ s.layer.ranks.flatten) : 1 ≤ (s.layer.blocks.get i).weight := by
    apply ok.1.positive; rw [flatten_rank]; exact List.mem_map_of_mem mem
  obtain ⟨res,resRun,insEq,head,catalog',_,reports,work⟩ := add_on hs g h state p ins ran catalog pos stored
    (by change Apart P (s.layer.ranks.flatten.map s.layer.blocks.get); simpa only [flatten_rank] using ok.1.apart) fresh
  have size := (epoch_fit P s.layer ok.1 n ok.2.1 large room p).2.2.2.2
  have shape : rankData v.layer.blocks.get v.layer.ranks = (carry P g x data).buckets :=
    insert_geometry hs (Head.project s) g p ins ok.1.distinct ran
  have geom := carry_buckets P g x data
  have bank := push_credit g P.weight (fun ks => (group P ks).ret) (group_weight P) d x data (geom ▸ size)
  rw [←geom,show P.weight x = 1 from P.leaf_weight p,Nat.mul_one] at bank
  let m := pushMass g P.weight (fun ks => (group P ks).ret) x data
  have hide := hidden_after_carry hs g x data
  have rank : d+1 ≤ 6*j := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (epoch_scales large).2.2.2.1
  let sel := plan g s.layer.ranks
  have headCost : sel.first.length < g := first_budget g (pow_pos (by decide) _) _
  have degreeBound : g ≤ j := (epoch_scales large).2.2.2.2
  have origin := add_origin hs state g h p res resRun
  let one := (build base h [p]).ret
  let changes := publish h c one.next one.tree s.layer.ranks (journal hs g 0 x data).steps
  have count := publish_issues hs h g 0 pos (Nat.pow_le_pow_right (by decide : 0<2) (epoch_scales large).1)
    c s.layer.blocks one.next one.tree x s.layer.ranks
  change issued changes.changes*h+x.weight+h*(carry P g x data).buckets.flatten.length ≤ m+h*(data.flatten.length+1) at count
  have issuedPhysical : res.issues=one.born.length+issued changes.changes := by
    unfold Added.issues; rw [origin.2.2.1,origin.2.2.2.1,insEq]; rfl
  have seed := Nat.mul_le_mul_right h (singleton_issues base h p pos)
  change one.born.length*h ≤ 1*h at seed
  have chunks : res.issues*h+issueBank P h v ≤ issueBank P h s+2*h+2*(d+1) := by
    change res.issues*h+(h*_+2*reserve P.weight d _+mass invisible _) ≤
      (h*data.flatten.length+2*reserve P.weight d data+mass invisible data)+2*h+2*(d+1)
    rw [shape,issuedPhysical,Nat.add_mul]
    change m+reserve P.weight d _=reserve P.weight d data+(d+1) at bank
    change mass invisible (carry P g x data).buckets ≤ mass invisible data+m at hide
    simp only [Nat.mul_add,Nat.mul_one,Nat.one_mul] at count seed
    omega
  refine ⟨v,res,resRun,head,good,live,catalog',insEq ▸ reports,insEq ▸ rfl,origin.1,insEq ▸ lookup,chunks,?_⟩
  change z.time+(7*outerCredit P v+72*reserve P.weight d _ + 32*mass invisible _) ≤
    (7*outerCredit P s+72*reserve P.weight d data+32*mass invisible data)+_
  rw [shape]
  change z.time ≤ 7*out.time+40*m+sel.first.length+35 at work
  change out.time+outerCredit P v ≤ outerCredit P s+3200*(A.factor+P.factor+1)*j at core
  change m+reserve P.weight d _ = _ at bank
  change mass invisible (carry P g x data).buckets ≤ mass invisible data+m at hide
  nlinarith

end DCH.Parametric.Outer.Catalog
