module

public import DCH.Parametric.CatalogCredit

/-! Deletion with the same epoch potential as insertion. The loss of
hidden-line credits pays for the whole newly exposed interval. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic BlockState Tournament ChainTree Cslib.Algorithms.Lean
open scoped Classical

theorem remove_budget {σ ops rep φ C H D j t} (hs : Merger.Spec (σ := σ) ops rep φ C) {A : Instance H D}
    (s : EpochState (Block rep) H A j t) (chunks : Cache Tree (epochHeight j)) (base : ℕ)
    (catalog : (Store.mk (Head.project s) chunks base).Valid (rankBudget j))
    (n : ℕ) (ok : s.OK (primary hs) n) (mon : Monotone D)
    (i : Address) (c : Cell (epochHeight j)) (cell : s.directory.cells i = some c) (alive : c.live=true)
    (large : 256 ≤ j) (cap : n ≤ 2^(j+1)) :
    let P := primary hs
    let store := Store.mk (Head.project s) chunks base
    let h := rankBudget j
    let out := store.remove hs h ok.2.2 i
    ∃ (v : EpochState (Block rep) H A j t) (res : Removed rep (epochHeight j)),
      out.ret=some res ∧ res.store.head=Head.project v ∧ v.OK P n ∧ v.layer.live P=(s.layer.live P).erase c.line ∧
      res.store.Valid h ∧ (res.primary.hit=true ↔ c.line ∈ UpperChain (s.layer.blocks.get c.slot).lines) ∧
      res.primary.exposed=JoinDelete.newlyVisible (s.layer.blocks.get c.slot).lines ((s.layer.blocks.get c.slot).lines.erase c.line) ∧
      res.primary=⟨Head.project v,c.slot,c.line,s.layer.blocks.get c.slot,res.primary.hit,res.primary.exposed⟩ ∧
      v.layer.ranks=s.layer.ranks ∧
      (∀ k, (v.layer.blocks.get k).lines=if k=c.slot then (s.layer.blocks.get c.slot).lines.erase c.line else (s.layer.blocks.get k).lines) ∧
      res.issues*h+issueBank P h v ≤ issueBank P h s+7*h ∧
      out.time+credit P v ≤ credit P s+6000*(A.factor+P.factor+1)*(j+1)+7*A.factor*(D (2*blockCap j)+1) := by
  let P := primary hs
  let h := rankBudget j
  let b := s.layer.blocks.get c.slot
  let data := rankData s.layer.blocks.get s.layer.ranks
  let store := Store.mk (Head.project s) chunks base
  let outer := store.head.erase hs ok.2.2 i
  let z := store.remove hs h ok.2.2 i
  obtain ⟨v,hit,fresh,run,good,live,seen,report,ranks,fields,weights,headCost⟩ :=
    erase_detailed hs s n ok mon i c cell alive large cap
  let del : Deletion rep _ := ⟨Head.project v,c.slot,c.line,b,hit,fresh⟩
  have mem : c.line ∈ b.lines := (ok.2.2.points _ _).2 ⟨i,c,cell,rfl,alive,rfl⟩
  have positive : 0<h := Nat.add_pos_left (by decide) _
  obtain ⟨res,done,same,orig,known,_,patchInfo,work⟩ := remove_on hs h store ok.2.2 catalog positive i del run rfl mem seen report fields
  have room : c.slot ∈ s.layer.ranks.flatten := by
    by_contra! absent
    have e : b.lines = ∅ := by change P.lines (s.layer.blocks.get c.slot)=∅; rw [ok.1.unused _ absent,P.empty_set]
    exact Finset.notMem_empty _ (e ▸ mem)
  have total := single_change ChainTree.hidden (fun k => (v.layer.blocks.get k).lines)
    (fun k => (s.layer.blocks.get k).lines) c.slot s.layer.ranks.flatten room (List.nodup_append.mp ok.1.distinct).1
      (fun k ne => (fields k).trans (ite_eq_right ne))
  have vSlot : (v.layer.blocks.get c.slot).lines=b.lines.erase c.line := (fields c.slot).trans (ite_eq_left rfl)
  have hide : mass invisible (rankData v.layer.blocks.get v.layer.ranks)+ChainTree.hidden b.lines =
      mass invisible data+ChainTree.hidden (b.lines.erase c.line) := by
    simpa only [data,mass,invisible,flatten_rank,List.map_map,Function.comp_def,ranks,vSlot,b] using total
  have hsiz : b.weight ≤ n := weight_le_history P s.layer ok.1 _ n ok.2.1 _
  have logarithm : b.weight.log2 ≤ j+1 := by
    rw [Nat.log2_eq_log_two]
    exact (Nat.log_mono_right (b := 2) (hsiz.trans cap)).trans_eq (Nat.log_pow (by decide) _)
  have dep : epochHeight j ≤ 4*(j+1) := (epoch_scales large).2.1.trans (Nat.mul_le_mul_left 4
    (Nat.add_le_add_right ((Nat.sub_le ..).trans (Nat.log_le_self _ _)) 1))
  have hh : h ≤ 6*j := (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (epoch_scales large).2.2.2.1)
  have banks : reserve P.weight h (rankData v.layer.blocks.get v.layer.ranks)=reserve P.weight h data := by
    rw [ranks]; apply rank_reserve_congr; exact weights
  have count : res.issues*h ≤ fresh.length+7*h := by
    cases ep : res.patch with
    | none => simp [Removed.issues,ep]
    | some a =>
      obtain ⟨_,_,_,_,_,_,_,_,hb⟩ := patchInfo a (by rw [ep]; rfl)
      simpa only [Removed.issues,ep,Option.map_some,Option.getD_some] using hb
  have spend := hidden_delete mem
  rw [←report] at spend
  change fresh.length+ChainTree.hidden (b.lines.erase c.line) ≤ ChainTree.hidden b.lines at spend
  have slots : (rankData v.layer.blocks.get v.layer.ranks).flatten.length=data.flatten.length := by
    simp only [ranks,data,flatten_rank,List.length_map]
  have issues : res.issues*h+issueBank P h v ≤ issueBank P h s+7*h := by
    change res.issues*h+(h*_+2*reserve P.weight h _+mass invisible _) ≤
      (h*data.flatten.length+2*reserve P.weight h data+mass invisible data)+7*h
    rw [banks,slots]; omega
  refine ⟨v,res,done,same,good,live,known,orig ▸ seen,orig ▸ report,?_,ranks,fields,issues,?_⟩
  · rw [orig]

  change z.time+(7*outerCredit P v+72*reserve P.weight h _+32*mass invisible _) ≤
    (7*outerCredit P s+72*reserve P.weight h data+32*mass invisible data)+_+_
  change outer.time+outerCredit P v ≤ outerCredit P s+500*(A.factor+P.factor+1)*(j+1)+A.factor*(D (2*blockCap j)+1) at headCost
  change z.time+32*ChainTree.hidden (b.lines.erase c.line) ≤ outer.time+32*ChainTree.hidden b.lines+129*b.weight.log2+200*h+4*epochHeight j+46 at work
  rw [banks]; nlinarith

end DCH.Parametric.Outer.Catalog
