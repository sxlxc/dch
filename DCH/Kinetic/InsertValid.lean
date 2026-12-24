module

public import DCH.Kinetic.Layer

/-! Re-establishment of the complete fixed-epoch layer invariant by actual
insertion, including free slots and blocks with no surviving live lines. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic

open Tournament Rebuild

theorem insert_observed {K H D h} (P : Primary K) {A : Instance H D} {t} (s : Layer K A t h)
    (ok : s.OK P) (a : Point) (fresh : a ∉ s.live P) (g B : ℕ) (cap : s.ranks.flatten.length ≤ B)
    (room : ∀ i, ((plan g s.ranks).finish i).flatten.length ≤ B)
    (allocated : B ≤ s.ranks.flatten.length + s.free.length) :
    let leaf := P.singleton a
    let phy := readCarry P g s.blocks leaf.ret s.ranks
    let z := carry P g leaf.ret (rankData s.blocks.get s.ranks)
    ∃ next, (s.insert P g a).ret = some next ∧ next.live P = insert a (s.live P) ∧
      rankData next.blocks.get next.ranks = z.buckets ∧
      (s.insert P g a).time + storeCredit A (2*B) next.secondary.metadata next.secondary.heap.data ≤
        leaf.time+phy.time+storeCredit A (2*B) s.secondary.metadata s.secondary.heap.data+
          (9*storeCharge A (2*B)+13*h+8)*(phy.selection.retired.length+1)+phy.selection.levels+
          P.factor*logBudget (P.weight phy.entry) ∧ next.OK P := by
  let bs := rankData s.blocks.get s.ranks
  let x := (P.singleton a).ret
  let z := carry P g x bs
  let p := plan g s.ranks
  let keep := p.first++p.tail.flatten
  have back : s.ranks.flatten = p.retired++keep := by simpa [p,keep,List.append_assoc] using plan_partition g s.ranks
  have seed : Route h := (winner s.secondary.events).ret
  have avail : p.retired++s.free ≠ [] := plan_available g s.ranks s.free seed ((room seed).trans allocated)
  obtain ⟨r,remaining,pick⟩ := List.exists_cons_of_ne_nil avail
  let blocks := (Layer.putBlock P s.blocks p.retired r z.entry).ret
  let pub := s.secondary.publish P p.retired r z.entry
  let out : Layer K A t h := ⟨p.finish r,remaining,blocks,pub.1,cursorPut s.refs p.retired r (cursorName P z.entry t)⟩
  have phy := readCarry_spec P g s.blocks x s.ranks
  have ran : (s.insert P g a).ret = some out := by
    simp only [Layer.insert,show (P.singleton a).ret = x from rfl,phy.1,phy.2.1]
    rw [show (plan g s.ranks).retired++s.free = r::remaining from pick]
  have ranks_ok : rankData blocks.get (p.finish r) = z.buckets := (finish_valid P g s.blocks x s.ranks s.free ok.distinct r remaining pick).1
  have nodup := (finish_valid P g s.blocks x s.ranks s.free ok.distinct r remaining pick).2
  have fx : P.lines x = {a} := P.leaf_set a
  have sep : Apart P (x::bs.flatten) := by
    refine List.pairwise_cons.mpr ⟨?_,ok.apart⟩
    intro k hk; rw [fx,Finset.disjoint_singleton_left]
    exact fun hm => fresh ((mem_blockUnion ..).2 ⟨k,hk,hm⟩)
  have zl := carry_live P g x bs sep
  have lin : out.live P = insert a (s.live P) := by
    change blockUnion P (rankData blocks.get (p.finish r)).flatten = _
    rw [ranks_ok,zl.1,fx,Finset.singleton_union]; rfl
  have final : (p.finish r).flatten = r::keep := flatten_finish p r
  have separate : (p.retired++keep).Nodup := back ▸ (List.nodup_append.mp ok.distinct).1
  have restnd : r ∉ keep := (List.nodup_cons.mp (final ▸ (List.nodup_append.mp nodup).1)).1
  have removed : List.Disjoint p.retired keep := by
    intro j hj hk; exact (List.nodup_append.mp separate).2.2 j hj j hk rfl
  have unused (i : Route h) (hi : i ∉ s.ranks.flatten) : s.secondary.records.get i = none :=
    (ok.answers i).vacant.2 (by rw [ok.unused i hi,P.empty_set])
  have nowVacant : r ∈ p.retired ∨ s.secondary.records.get r = none := by
    have member : r ∈ p.retired++s.free := pick ▸ List.mem_cons_self
    rcases List.mem_append.mp member with hr|hf
    · exact Or.inl hr
    · exact Or.inr (unused r (fun old => (List.nodup_append.mp ok.distinct).2.2 r old r hf rfl))
  let R := entriesAt s.secondary.records keep
  have splitact := ok.active
  rw [back,entries_append] at splitact
  have subset : s.secondary.metadata.active.card ≤ B := ok.active ▸ (entries_count ..).trans cap
  have small : R.card+1 ≤ B := by
    have bound := room r
    rw [show ((plan g s.ranks).finish r).flatten = r::keep from final,List.length_cons] at bound
    exact (Nat.add_le_add_right (entries_count ..) 1).trans bound
  have rem : s.secondary.metadata.active \ entriesAt s.secondary.records p.retired = R := by
    have hb : Apart P ((p.retired++keep).map s.blocks.get) := by simpa only [←back,←flatten_rank] using ok.apart
    have dis := entries_disjoint P s.blocks s.secondary.records t ok.answers p.retired keep hb
    rw [splitact]; ext q
    simp only [Finset.mem_sdiff,Finset.mem_union]
    change (_ ∨ q ∈ R) ∧ _ ↔ q ∈ R
    exact ⟨fun hh => hh.1.resolve_left hh.2,fun hq => ⟨Or.inr hq,fun hm => Finset.disjoint_left.mp dis hm hq⟩⟩
  obtain ⟨qr,qa,qh,qe,qc,pay⟩ := publish_ok P s.secondary p.retired r z.entry (List.nodup_append.mp separate).1 nowVacant B subset R rem small
  have blockAt := (Layer.putBlock_spec P s.blocks p.retired r z.entry).1
  have bHome : blocks.get r = z.entry := by simpa using blockAt r
  have writes (j : Route h) (ne : j ≠ r) :
      blocks.get j = if j ∈ p.retired then P.empty else s.blocks.get j := (blockAt j).trans (ite_eq_right ne)
  change pub.1.metadata.active = entrySet (pub.1.records.get r) ∪ R at qa
  change ∀ j, j ≠ r → pub.1.records.get j = _ at qc
  change ∀ j, read pub.1.events j = if j=r then endpoint (pub.1.records.get r) else _ at qe
  let cache := pub.1.records
  have other (j : Route h) (hj : j ∈ keep) : cache.get j = s.secondary.records.get j := by
    have ne : j ≠ r := by rintro rfl; exact restnd hj
    exact (qc j ne).trans (ite_eq_right (fun hh => removed hh hj))
  have insideEntry : P.lines z.entry ⊆ out.live P := by
    intro q hq
    have cert : z.entry ∈ z.buckets.flatten := by rw [←ranks_ok,flatten_rank,final]; exact List.mem_map.mpr ⟨r,by simp,bHome⟩
    exact (mem_blockUnion ..).2 ⟨_,ranks_ok ▸ cert,hq⟩
  refine ⟨out,ran,lin,ranks_ok,?_,?_⟩
  · let ph := readCarry P g s.blocks x s.ranks
    have cost : (s.insert P g a).time = (P.singleton a).time+ph.time+p.retired.length+p.levels+2+
        (Layer.putBlock P s.blocks p.retired r z.entry).time+pub.2 := by
      simp only [Layer.insert,show (P.singleton a).ret = x from rfl,phy.1,phy.2.1]
      rw [show (plan g s.ranks).retired++s.free = r::remaining from pick]
    have ec : (Layer.putBlock P s.blocks p.retired r z.entry).time = _ := (Layer.putBlock_spec ..).2
    change pub.2+storeCredit A (2*B) pub.1.metadata pub.1.heap.data ≤
      storeCredit A (2*B) s.secondary.metadata s.secondary.heap.data+
      (9*storeCharge A (2*B)+10*h+5)*(p.retired.length+1)+P.factor*logBudget (P.weight z.entry) at pay
    change (s.insert P g a).time + storeCredit A (2*B) pub.1.metadata pub.1.heap.data ≤
      (P.singleton a).time+ph.time+storeCredit A (2*B) s.secondary.metadata s.secondary.heap.data+
      (9*storeCharge A (2*B)+13*h+8)*(ph.selection.retired.length+1)+ph.selection.levels+
      P.factor*logBudget (P.weight ph.entry)
    have pl : ph.selection = p := phy.1
    have pe : ph.entry = z.entry := phy.2.1
    rw [cost,ec,pl,pe]; nlinarith
  constructor
  · exact nodup
  · intro i; exact (allocate_partition g s.ranks s.free r remaining pick).mem_iff.mpr (ok.complete i)
  · exact ranks_ok ▸ zl.2
  · intro k hk
    change k ∈ (rankData blocks.get (p.finish r)).flatten at hk
    rw [ranks_ok] at hk
    obtain ⟨after,prior,fin⟩ := carry_partition P g x bs
    change z.buckets.flatten = z.entry::after at fin
    rcases List.mem_cons.mp (fin ▸ hk) with he|hm
    · rw [he,(carry_entry P g x bs sep).2,P.leaf_weight]; omega
    · exact ok.positive k (prior ▸ List.mem_append_right _ hm)
  · intro j hj
    rw [final] at hj
    simp only [List.mem_cons,not_or] at hj
    obtain ⟨ne,nk⟩ := hj
    change blocks.get j = P.empty
    rw [writes j ne]; split
    · rfl
    next hn => exact ok.unused j (by rw [back]; simp [nk,hn])
  · intro j
    change SeekOK (P.lines (blocks.get j)) t (pub.1.records.get j)
    by_cases same : j = r
    · subst j; rw [bHome]; exact qr
    · rw [writes j same,qc j same]
      split
      · rw [P.empty_set]; exact ⟨by simp,by simp⟩
      · exact ok.answers j
  · intro j
    change read pub.1.events j = endpoint (pub.1.records.get j)
    rw [qe]
    by_cases same : j = r
    · simp [same]
    · rw [ite_eq_right same,qc j same]; split
      · rfl
      · apply ok.keys
  · change pub.1.metadata.active = entriesAt pub.1.records (p.finish r).flatten
    rw [qa,final]
    change _ = entrySet _ ∪ entriesAt cache keep
    rw [entries_congr cache _ keep other]
  · exact qh.trans (Finset.union_subset insideEntry (ok.held.trans (lin ▸ Finset.subset_insert ..)))
  · intro j
    change SlotCursor P (blocks.get j) (pub.1.records.get j) ((cursorPut s.refs p.retired r _).get j)
    rw [cursorPut_get]
    by_cases eq : j=r
    · subst j
      rw [ite_eq_left rfl,bHome]
      exact (s.secondary.publish_here P p.retired r z.entry) ▸ seek_cursor P z.entry t
    · rw [ite_eq_right eq,writes j eq,qc j eq]
      split
      · trivial
      · exact ok.located j

theorem insert_valid {K H D h} (P : Primary K) {A : Instance H D} {t} (s : Layer K A t h)
    (ok : s.OK P) (a : Point) (fresh : a ∉ s.live P) (g B : ℕ) (cap : s.ranks.flatten.length ≤ B)
    (room : ∀ i, ((plan g s.ranks).finish i).flatten.length ≤ B)
    (allocated : B ≤ s.ranks.flatten.length + s.free.length) :
    ∃ next, (s.insert P g a).ret = some next ∧ next.OK P ∧ next.live P = insert a (s.live P) := by
  obtain ⟨next,r,live,_,_,hv⟩ := insert_observed P s ok a fresh g B cap room allocated
  exact ⟨next,r,hv,live⟩

end DCH.Kinetic
