module

public import DCH.Kinetic.OwnedUpdate

/-! The owner table after publishing a new insertion record and the surviving
old records from promoted blocks. The external addresses of all previous
records are preserved. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic

open Tournament

def publishedLines {h} (L : Route h → Finset Point) (rs : List (Route h)) (r : Route h) (a : Point) (j : Route h) :=
  if j=r then insert a ((rs.toFinset).biUnion L) else if j ∈ rs then ∅ else L j

def publishedWeight {h} (W : Route h → ℕ) (rs : List (Route h)) (r : Route h) (j : Route h) :=
  if j=r then 1+(rs.map W).sum else if j ∈ rs then 0 else W j

theorem Directory.retarget_ok {h} (d : Directory h) (L W) (ok : d.OK L W)
    (rs : List (Route h)) (r : Route h) (a : Point) (space : r ∈ rs ∨ d.handles.get r = [])
    (fresh : ∀ i z, d.cells i = some z → z.live = true → z.line ≠ a) :
    (d.install rs r a).ret.OK (publishedLines L rs r a) (publishedWeight W rs r) := by
  let old := rs.flatMap d.handles.get
  let v := (d.install rs r a).ret
  let relocate (z : Cell h) := if z.slot ∈ rs then {z with slot := r} else z
  have g := (d.install_spec rs r a)
  change v.fresh = d.fresh+1 ∧ v.cells d.fresh = some ⟨a,r,true⟩ ∧ _ at g
  obtain ⟨vf,added,atCell,atSlot,_⟩ := g
  change ∀ i, i ≠ d.fresh → v.cells i = if i ∈ old then _ else _ at atCell
  change ∀ j, v.handles.get j = if j=r then d.fresh::old else if j ∈ rs then [] else d.handles.get j at atSlot
  have absent : d.cells d.fresh = none := by
    cases e : d.cells d.fresh with
    | none => rfl
    | some c => exact False.elim ((Nat.lt_irrefl _) (ok.allocated _ _ e))
  have byCell {i c} (get : d.cells i = some c) : i ∈ old ↔ c.slot ∈ rs := by
    constructor
    · intro hh; obtain ⟨j,hj,hm⟩ := List.mem_flatMap.mp hh
      obtain ⟨v,vc,own⟩ := (ok.refers i j).1 hm
      have e := Option.some.inj (vc.symm.trans get); subst v
      exact own ▸ hj
    · intro hh; exact List.mem_flatMap.mpr ⟨c.slot,hh,(ok.refers ..).2 ⟨c,get,rfl⟩⟩
  have before {i z} (get : d.cells i = some z) : v.cells i = some (relocate z) := by
    have ne := (ok.allocated _ _ get).ne
    rw [atCell _ ne]; by_cases huz : z.slot ∈ rs <;> simp [relocate,get,(byCell get),huz]
  have trace {i y} (get : v.cells i = some y) :
      (i = d.fresh ∧ y = ⟨a,r,true⟩) ∨ ∃ z, d.cells i = some z ∧ y = relocate z := by
    by_cases e : i=d.fresh
    · subst i; exact Or.inl ⟨rfl,Option.some.inj (get.symm.trans added)⟩
    · cases src : d.cells i with
      | none => rw [atCell i e] at get; simp [src] at get
      | some z => exact Or.inr ⟨z,rfl,Option.some.inj (get.symm.trans (before src))⟩
  have line (z : Cell h) : (relocate z).line = z.line := by unfold relocate; split <;> rfl
  have live (z : Cell h) : (relocate z).live = z.live := by unfold relocate; split <;> rfl
  have slot (z : Cell h) : (relocate z).slot = if z.slot ∈ rs then r else z.slot := by unfold relocate; split <;> rfl
  have newHome {i z} (get : d.cells i = some z) : (relocate z).slot = r ↔ z.slot ∈ rs := by
    rw [slot]; split
    next hh => simp [hh]
    next hn =>
      simp only [hn,iff_false]
      intro hr
      rcases space with used|empty
      · exact hn (hr ▸ used)
      · have hit := (ok.refers i r).2 ⟨z,get,hr⟩; simp [empty] at hit
  have other {j : Route h} (hj : j ≠ r) (z : Cell h) :
      (relocate z).slot = j ↔ z.slot ∉ rs ∧ z.slot = j := by
    rw [slot]; split <;> simp_all [Ne.symm hj]
  constructor
  · intro i y get; rw [vf]
    rcases trace get with ⟨rfl,_⟩|⟨z,hz,_⟩
    · exact Nat.lt_succ_self _
    · exact (ok.allocated _ _ hz).trans (Nat.lt_succ_self _)
  · intro j q
    constructor
    · intro hq
      by_cases home : j = r
      · subst j
        rw [publishedLines,ite_eq_left rfl] at hq
        rcases Finset.mem_insert.mp hq with rfl|hh
        · exact ⟨d.fresh,_,added,rfl,rfl,rfl⟩
        · obtain ⟨b,hb,mem⟩ := Finset.mem_biUnion.mp hh
          obtain ⟨i,z,cell,owner,az,eq⟩ := (ok.points b q).1 mem
          have hz : z.slot ∈ rs := owner ▸ List.mem_toFinset.mp hb
          exact ⟨i,relocate z,before cell,(newHome cell).2 hz,(live z).trans az,(line z).trans eq⟩
      · rw [publishedLines,ite_eq_right home] at hq
        split at hq
        next => simp at hq
        next hn =>
          obtain ⟨i,z,cell,own,az,eq⟩ := (ok.points j q).1 hq
          exact ⟨i,relocate z,before cell,(other home z).2 ⟨own ▸ hn,own⟩,(live z).trans az,(line z).trans eq⟩
    · rintro ⟨i,z,get,own,az,eq⟩
      rcases trace get with ⟨rfl,rfl⟩|⟨y,src,rfl⟩
      · change r = j at own; change a=q at eq; subst j; subst q; simp [publishedLines]
      · have hz : q ∈ L y.slot := (ok.points y.slot q).2 ⟨i,y,src,rfl,(live y).symm.trans az,(line y).symm.trans eq⟩
        by_cases home : j=r
        · rw [home,publishedLines,ite_eq_left rfl,Finset.mem_insert]
          exact Or.inr (Finset.mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr ((newHome src).1 (own.trans home)),hz⟩)
        · obtain ⟨hn,hy⟩ := (other home y).1 own
          rw [publishedLines,ite_eq_right home,ite_eq_right (hy ▸ hn)]; exact hy ▸ hz
  · intro i j
    rw [atSlot]
    constructor
    · intro mem
      by_cases home : j=r
      · subst j; simp only [ite_true,List.mem_cons] at mem
        rcases mem with rfl|oldHit
        · exact ⟨_,added,rfl⟩
        · obtain ⟨b,hb,hit⟩ := List.mem_flatMap.mp oldHit
          obtain ⟨z,cell,own⟩ := (ok.refers i b).1 hit
          exact ⟨_,before cell,(newHome cell).2 (own ▸ hb)⟩
      · rw [ite_eq_right home] at mem
        split at mem
        next => simp at mem
        next hn =>
          obtain ⟨z,src,own⟩ := (ok.refers i j).1 mem
          exact ⟨_,before src,(other home z).2 ⟨own ▸ hn,own⟩⟩
    · rintro ⟨y,get,own⟩
      rcases trace get with ⟨rfl,rfl⟩|⟨z,src,rfl⟩
      · change r = j at own; subst j; simp
      · by_cases home : j=r
        · rw [home,ite_eq_left rfl,List.mem_cons]
          exact Or.inr ((byCell src).2 ((newHome src).1 (own.trans home)))
        · obtain ⟨hn,hy⟩ := (other home z).1 own
          rw [ite_eq_right home,ite_eq_right (hy ▸ hn)]
          exact (ok.refers i j).2 ⟨z,src,hy⟩
  · intro j; rw [atSlot]; unfold publishedWeight
    split
    · simp [old,List.length_flatMap,ok.sizes,Nat.add_comm]
    · split <;> simp [ok.sizes]
  · intro i j x y cx cy ax ay eq
    rcases trace cx with ⟨rfl,rfl⟩|⟨z,cz,rfl⟩ <;> rcases trace cy with ⟨rfl,rfl⟩|⟨w,cw,rfl⟩
    · rfl
    · exact False.elim (fresh j w cw ((live w).symm.trans ay) ((line w).symm.trans eq.symm))
    · exact False.elim (fresh i z cz ((live z).symm.trans ax) ((line z).symm.trans eq))
    · exact ok.unique i j z w cz cw ((live z).symm.trans ax) ((live w).symm.trans ay) ((line z).symm.trans (eq.trans (line w)))

end DCH.Kinetic
