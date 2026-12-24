module

public import DCH.Kinetic.BlockState

/-! Nondeterministic primary Join and Delete, with actual checked call
witnesses. Reclamation of both old indexes and the mark update are
included in the public work counts. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic.BlockState

open JoinDelete Merger CleanBlock ChainTree Finset Cslib.Algorithms.Lean

theorem published_eq {σ} {ops : Operations σ} {e : CallResult σ} {S}
    (rep : TreeRep (loadReport ops e).ret S) : reported ops e = UpperChain S := by
  let xs := (links none (reported ops e) none).reverse
  have eq := (build_ok xs).1.symm.trans rep
  have eq' := congrArg (fun ys : List Neighbors => (ys.reverse.map Neighbors.point)) eq
  simpa [xs,chainRecords,links_points] using eq'

structure Joined {σ ops rep} (a b : Core (σ := σ) rep) (after : Core rep) (work : ℕ) : Prop where
  eval : ∃ t e, UnionRun ops a.live b.live a.form b.form a.tree b.tree t e ∧
    after.tree = t.tree ∧ after.index = (loadReport ops e).ret ∧
    after.threads = (Threaded.load (reported ops e)).ret ∧
    work = rawTime t + (loadReport ops e).time + (Threaded.load (reported ops e)).time +
      indexSpace a.index + indexSpace b.index + Threaded.space a.threads + Threaded.space b.threads + 3

structure Erased {σ ops rep} (a : Core (σ := σ) rep) (p : Point) (after : Core rep) (work : ℕ) : Prop where
  eval : ∃ t hit fresh, DeleteRun ops a.form a.live (bare a.tree) p t hit fresh ∧
    after.tree = t.tree ∧ after.index = (update a.index p hit fresh).ret ∧
    after.threads = (Threaded.delete a.threads p hit fresh).ret ∧
    (hit = true ↔ p ∈ UpperChain a.lines) ∧ fresh = newlyVisible a.lines (a.lines.erase p) ∧
    work = rawTime t + (update a.index p hit fresh).time + (Threaded.delete a.threads p hit fresh).time +
      4*logBudget a.count + 3

theorem join_exists {σ ops rep φ C} (hs : Spec (σ := σ) ops rep φ C) (a b : Core rep)
    (dis : Disjoint a.lines b.lines) :
    ∃ after work, Joined (ops := ops) a b after work ∧ after.lines = a.lines ∪ b.lines ∧
      after.count = a.count+b.count ∧
      (work:ℤ)+after.funds φ C ≤ a.funds φ C + b.funds φ C + 400*((C:ℤ)+1)*(a.count+b.count) := by
  let S := a.lines ∪ b.lines
  obtain ⟨t,e,run,valid,fit,data,cap,idx,gross⟩ :=
    full_join hs a.tree b.tree a.valid b.valid a.fits b.fits a.generated b.generated a.cap b.cap a.live b.live dis
  change t.store = S at data
  have alive : remaining allLive t.store = S := by simp [remaining,allLive,data]
  have published := published_eq idx
  change reported ops e = UpperChain S at published
  let threads := Threaded.load (reported ops e)
  have tc : Threaded.Rep threads.ret S ∧ threads.time ≤ 14*(UpperChain S).length+3 := by
    simpa [threads,published] using Threaded.load_ok S
  have tcards : S.card ≤ a.count+b.count := by rw [←data]; exact cap
  have arena : threads.ret.next + hidden S ≤ a.count+b.count := by
    have sz := chain_size S
    change (reported ops e).length + hidden S ≤ _
    rw [published]; unfold ChainTree.hidden; omega
  let after : Core rep := ⟨a.form.join b.form,a.count+b.count,t.tree,allLive,(loadReport ops e).ret,
    .join a.generated b.generated,valid,fit,cap,fun _ _ => rfl,alive ▸ idx,threads.ret,alive ▸ tc.1,alive ▸ arena⟩
  let work := rawTime t + (loadReport ops e).time + threads.time + indexSpace a.index + indexSpace b.index +
    Threaded.space a.threads + Threaded.space b.threads + 3
  refine ⟨after,work,⟨t,e,run,rfl,rfl,rfl,rfl⟩,alive,rfl,?_⟩
  rw [account_split] at gross
  have ca := index_space a.indexed
  have cb := index_space b.indexed
  change indexSpace a.index ≤ 2*a.lines.card at ca
  change indexSpace b.index ≤ 2*b.lines.card at cb
  have f₁ := a.fit
  have f₂ := b.fit
  have pos := core_count_pos a.generated
  have bound : indexSpace a.index+indexSpace b.index+3 ≤ 5*(a.count+b.count) := by omega
  have ta := Threaded.space_le a.threaded
  have tb := Threaded.space_le b.threaded
  change Threaded.space a.threads ≤ a.threads.next+2*a.lines.card+1 at ta
  change Threaded.space b.threads ≤ b.threads.next+2*b.lines.card+1 at tb
  have ac := a.arena
  have bc := b.arena
  change a.threads.next+ChainTree.hidden a.lines ≤ a.count at ac
  change b.threads.next+ChainTree.hidden b.lines ≤ b.count at bc
  have hc : hidden S ≤ S.card := Nat.sub_le ..
  have extra : threads.time + Threaded.space a.threads + Threaded.space b.threads + 14*hidden S ≤
      36*(a.count+b.count) := by
    have sz := chain_size S
    have tc' := tc.2
    omega
  have money := Int.ofNat_le.mpr extra
  push_cast at money
  have sb := Int.ofNat_le.mpr bound
  push_cast at sb gross
  change (rawTime t + (loadReport ops e).time + threads.time + indexSpace a.index + indexSpace b.index +
    Threaded.space a.threads + Threaded.space b.threads + 3:ℕ)+
    ((bare t.tree).account φ C allLive + 27*(ChainTree.hidden after.lines:ℤ)) ≤ _
  rw [show after.lines = S from alive]
  unfold Core.funds
  push_cast
  change _ + _ + 13*(ChainTree.hidden S:ℤ) ≤ _ at gross
  nlinarith [Int.ofNat_le.mpr (show 1 ≤ a.count+b.count by omega),
    mul_nonneg (Int.natCast_nonneg C) (show 0 ≤ (a.count:ℤ)+b.count-1 by exact_mod_cast (by omega : (0:ℤ) ≤ a.count+b.count-1)),
    Int.natCast_nonneg (ChainTree.hidden a.lines),Int.natCast_nonneg (ChainTree.hidden b.lines)]

theorem erase_exists {σ ops rep φ C} (hs : Spec (σ := σ) ops rep φ C) (a : Core rep) (p : Point)
    (member : p ∈ a.lines) :
    ∃ after work, Erased (ops := ops) a p after work ∧ after.lines = a.lines.erase p ∧ after.count = a.count ∧
      (work:ℤ)+after.funds φ C ≤ a.funds φ C + 400*((C:ℤ)+1)*logBudget a.count := by
  obtain ⟨t,hit,out,run,valid,fit,root,data,report,hit_ok,sub,idx,gross⟩ :=
    checked_delete_index hs a.form (bare a.tree) a.valid a.fits a.live a.root a.index a.indexed p member
  let z := update a.index p hit out
  let threads := Threaded.delete a.threads p hit out
  have result := Threaded.delete_ok a.threaded member hit hit_ok
  change out = newlyVisible (remaining a.live a.tree.store) ((remaining a.live a.tree.store).erase p) at report
  dsimp only at result
  rw [←report] at result
  obtain ⟨linked,cap',more⟩ := result
  change threads.ret.next+hidden (a.lines.erase p) ≤ a.threads.next+hidden a.lines at cap'
  change threads.time+14*hidden (a.lines.erase p) ≤ 14*hidden a.lines+50*logBudget a.lines.card at more
  have paid := Int.ofNat_le.mpr more
  push_cast at paid
  let next := markBit a.live p
  have live : remaining next t.store = a.lines.erase p := data
  let after : Core rep := ⟨a.form,a.count,t.tree,next,z.ret,a.generated,valid,fit,(card_le_card sub).trans a.cap,root,live ▸ idx,threads.ret,live ▸ linked,live ▸ cap'.trans a.arena⟩
  let work := rawTime t+z.time+threads.time+4*logBudget a.count+3
  refine ⟨after,work,⟨t,hit,out,run,rfl,rfl,rfl,hit_ok,report,rfl⟩,live,rfl,?_⟩
  rw [account_split] at gross
  have logle := Rebuild.logBudget_mono a.fit
  have lg : 1 ≤ logBudget a.count := Nat.le_add_right ..
  have pay := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr lg) (Int.natCast_nonneg C)
  change (rawTime t:ℤ)+(bare t.tree).account φ C next+z.time+13*(ChainTree.hidden (a.lines.erase p):ℤ) ≤
    (bare a.tree).account φ C a.live + 13*(ChainTree.hidden a.lines:ℤ)+4*((C:ℤ)+1)+164*logBudget a.lines.card at gross
  change ((rawTime t+z.time+threads.time+4*logBudget a.count+3:ℕ):ℤ)+
    ((bare t.tree).account φ C next+27*(ChainTree.hidden after.lines:ℤ)) ≤ _
  rw [show after.lines = a.lines.erase p from live]
  unfold Core.funds
  push_cast
  nlinarith [Int.ofNat_le.mpr logle,Int.ofNat_le.mpr lg]

end DCH.Kinetic.BlockState
