module

public import DCH.Kinetic.RemoveSlot

/-! Delete from an epoch layer at the owning slot and preserve the cached
structure and all untouched ranks, including when the block becomes empty. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic

open Rebuild Tournament Cslib.Algorithms.Lean

theorem after_edit_apart {K h} (P : Primary K) (before after : Cache K h) (rs : List (Route h))
    (good : Apart P (rs.map before.get)) (sub : ∀ j, P.lines (after.get j) ⊆ P.lines (before.get j)) :
    Apart P (rs.map after.get) := by
  unfold Apart at *
  rw [List.pairwise_map] at *
  exact good.imp (fun hab => hab.mono (sub _) (sub _))

theorem entries_replace {h} (old new : Cache (Option Record) h) (rs : List (Route h)) (r : Route h)
    (hr : r ∈ rs) (keep : ∀ i, i ≠ r → new.get i = old.get i) :
    entriesAt new rs = entrySet (new.get r) ∪ entriesAt old (outsider rs r) := by
  ext p; simp only [mem_entries,Finset.mem_union]
  constructor
  · rintro ⟨i,hi,hp⟩
    by_cases e : i = r
    · exact Or.inl (e ▸ hp)
    · exact Or.inr ⟨i,List.mem_filter.mpr ⟨hi,by simpa using e⟩,keep i e ▸ hp⟩
  · rintro (hp|⟨i,hi,hp⟩)
    · exact ⟨r,hr,hp⟩
    · obtain ⟨hi,ne⟩ := List.mem_filter.mp hi
      exact ⟨i,hi,(keep i (of_decide_eq_true ne)).symm ▸ hp⟩

def Layer.eraseAt {K H D t h} {A : Instance H D} (P : Primary K) (s : Layer K A t h)
    (r : Route h) (p : Point) : TimeM ℕ (Layer K A t h) :=
  let ss := s.secondary
  let del := P.erase (s.blocks.get r) p
  let ans := P.seek del.ret t
  let forced := ss.heap.deactivate p true
  let snap : Snapshot A (some t) h :=
    ⟨ss.events,ss.valid,ss.records,ss.metadata.deactivate p true,forced.ret⟩
  let updated := snap.write r ans.ret
  let slots := s.blocks.put r del.ret
  let refs := (s.refs.put r (cursorName P del.ret t)).ret
  ⟨⟨s.ranks,s.free,slots.ret,updated.ret,refs⟩,(h+1)+del.time+ans.time+(forced.time+updated.time)+slots.time⟩

theorem eraseAt_correct {K H D t h} {A : Instance H D} (P : Primary K) (s : Layer K A t h)
    (ok : s.OK P) (mon : Monotone D) (r : Route h) (p : Point) (member : p ∈ P.lines (s.blocks.get r))
    (B : ℕ) (cap : s.ranks.flatten.length ≤ B) :
    let step := s.eraseAt P r p
    let v := step.ret
    let k := s.blocks.get r
    let post := v.blocks.get r
    v.OK P ∧ v.live P = (s.live P).erase p ∧
      (∀ j, P.weight (v.blocks.get j) = P.weight (s.blocks.get j)) ∧
      step.time+(P.bank post+storeCredit A (2*B) v.secondary.metadata v.secondary.heap.data+
        scanUnit A B h*(unseen (P.lines post) t).card) ≤
        (P.bank k+storeCredit A (2*B) s.secondary.metadata s.secondary.heap.data+
        scanUnit A B h*(unseen (P.lines k) t).card) + 2*P.factor*logBudget (P.weight k) +
        13*storeCharge A (2*B)+14*h+8+A.factor*(D (2*B)+1) := by
  let step := s.eraseAt P r p
  let v := step.ret
  let xs := s.ranks.flatten
  let other := outsider xs r
  let rest := blockUnion P (other.map s.blocks.get)
  let outside := entriesAt s.secondary.records other
  have hr : r ∈ xs := by
    by_contra! hn
    have bad := ok.unused r hn
    rw [bad,P.empty_set] at member; simp at member
  obtain ⟨old,decomp,split,vld,size⟩ := remove_parts P s.blocks s.secondary.records xs r hr
    (List.nodup_append.mp ok.distinct).1 (by simpa only [flatten_rank,xs] using ok.apart) t ok.answers
  have all : s.live P = P.lines (s.blocks.get r) ∪ rest := by simpa only [Layer.live,flatten_rank] using old
  obtain ⟨sets,weights,_,events,curr,others,_,active,alive,cost⟩ := deleteAt_ok P A mon s.secondary.heap s.blocks
    s.secondary.events s.secondary.records r p member s.secondary.valid rest (s.live P) all decomp ok.held
    outside vld (ok.active.trans split) (ok.answers r) B (size.trans cap)
  change ∀ j, P.lines (v.blocks.get j) = if j=r then (P.lines (s.blocks.get r)).erase p else _ at sets
  change ∀ j, P.weight (v.blocks.get j) = _ at weights
  change ∀ j, read v.secondary.events j = if j=r then endpoint (v.secondary.records.get r) else _ at events
  change SeekOK ((P.lines (s.blocks.get r)).erase p) t (v.secondary.records.get r) at curr
  change ∀ j, j ≠ r → v.secondary.records.get j = _ at others
  change v.secondary.metadata.active = entrySet (v.secondary.records.get r) ∪ outside at active
  have keep (j : Route h) (ne : j ≠ r) : v.blocks.get j = s.blocks.get j := (s.blocks.get_put ..).trans (ite_eq_right ne)
  have hnew : v.live P = (s.live P).erase p := by
    ext q
    simp only [Layer.live,flatten_rank,mem_blockUnion,List.mem_map,Finset.mem_erase]
    have order : p ∉ rest := Finset.disjoint_left.mp decomp member
    constructor
    · rintro ⟨_,⟨i,hi,rfl⟩,hm⟩
      change q ∈ P.lines (v.blocks.get i) at hm
      rw [sets] at hm
      by_cases eq : i=r
      · subst i; simp only [ite_true,Finset.mem_erase] at hm
        exact ⟨hm.1,_,⟨r,hi,rfl⟩,hm.2⟩
      · rw [ite_eq_right eq] at hm
        have hrest : q ∈ rest := (mem_blockUnion ..).2 ⟨_,List.mem_map.mpr
          ⟨i,List.mem_filter.mpr ⟨hi,by simpa using eq⟩,rfl⟩,hm⟩
        exact ⟨fun e => order (e ▸ hrest),_,⟨i,hi,rfl⟩,hm⟩
    · rintro ⟨ne,_,⟨i,hi,rfl⟩,hm⟩
      refine ⟨_,⟨i,hi,rfl⟩,?_⟩
      rw [sets]; split
      next e => exact Finset.mem_erase.mpr ⟨ne,e ▸ hm⟩
      next => exact hm
  refine ⟨?_,hnew,weights,cost⟩
  constructor
  · exact ok.distinct
  · exact ok.complete
  · rw [flatten_rank]
    apply after_edit_apart P s.blocks v.blocks xs (by simpa only [flatten_rank,xs] using ok.apart)
    intro j; rw [sets]; split
    next e => subst j; exact Finset.erase_subset ..
    next => exact fun _ h => h
  · intro k hk
    rw [flatten_rank] at hk
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hk
    rw [weights]; exact ok.positive _ (by rw [flatten_rank]; exact List.mem_map_of_mem hj)
  · intro j hj
    have ne : j ≠ r := by rintro rfl; exact hj hr
    exact (keep j ne).trans (ok.unused j hj)
  · intro j
    change SeekOK (P.lines (v.blocks.get j)) t (v.secondary.records.get j)
    by_cases e : j = r
    · subst j; simpa only [sets,ite_true] using curr
    · rw [keep j e,others j e]; exact ok.answers j
  · intro j
    change read v.secondary.events j = endpoint (v.secondary.records.get j)
    rw [events]; split
    next e => subst j; rfl
    next ne => rw [others j ne]; exact ok.keys j
  · exact active.trans (entries_replace s.secondary.records v.secondary.records xs r hr others).symm
  · exact hnew ▸ alive
  · intro j
    let del := (P.erase (s.blocks.get r) p).ret
    change SlotCursor P (v.blocks.get j) (v.secondary.records.get j) ((s.refs.put r (cursorName P del t)).ret.get j)
    rw [Cache.get_put]
    by_cases eq : j = r
    · subst j
      have de : v.blocks.get r = del := by simp [v,step,Layer.eraseAt,Cache.get_put,del]
      have record_eq : v.secondary.records.get r = (P.seek del t).ret := by
        simp [v,step,Layer.eraseAt,Snapshot.write,Cache.get_put,del]
      rw [ite_eq_left rfl,de,record_eq]
      exact seek_cursor P del t
    · rw [ite_eq_right eq,keep j eq,others j eq]; exact ok.located j

end DCH.Kinetic
