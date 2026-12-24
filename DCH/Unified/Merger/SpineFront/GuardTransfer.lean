module
public import DCH.Unified.Merger.SpineFront.GuardPins
import Mathlib.Tactic


@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open Extract CutList
variable {τ : Params} {vs pre tail old newLane : List Loc} {lo pivot hi v w : Loc}
  {c : Cut}

/-- Which fresh points may belong to a surviving cut. The last clause deals
with a pivot that was clipped by that very cut. -/
structure PacketRun (τ : Params) (newLane : List Loc) (lo pivot hi : Loc)
    (vs : List Loc) (c : Cut) : Prop where
  localHit : ∀ t ∈ vs, t.shortcut = some c.addr →
    lo.shortcut = some c.addr ∨ pivot.shortcut = some c.addr ∨ hi.shortcut = some c.addr
  convex : ∀ a ∈ newLane, ∀ b ∈ newLane, ∀ q ∈ newLane,
    a.shortcut = some c.addr → b.shortcut = some c.addr →
    abscissa τ a < abscissa τ q → abscissa τ q < abscissa τ b → q.shortcut = some c.addr
  retained : pivot.shortcut = some c.addr → ∀ t ∈ vs, t.shortcut = some c.addr

private theorem oldGap (oldSpan : old = pre ++ lo :: pivot :: hi :: tail)
    (ord : ordered τ old) :
    abscissa τ lo < abscissa τ pivot ∧ abscissa τ pivot < abscissa τ hi ∧
    ∀ t ∈ old, t ≠ pivot → abscissa τ t ≤ abscissa τ lo ∨ abscissa τ hi ≤ abscissa τ t := by
  have span : old = (pre ++ [lo]) ++ [pivot] ++ hi :: tail := by simp [oldSpan]
  obtain ⟨_,_,u,d,inner⟩ := gap_bounds span ord
  refine ⟨d _ (by simp),u _ (by simp),?_⟩
  intro t mt ne
  by_contra! bad
  exact ne (List.mem_singleton.mp (inner t mt bad.1 bad.2))

private theorem outsidePacket (oldSpan : old = pre ++ lo :: pivot :: hi :: tail)
    (newSpan : newLane = (pre ++ [lo]) ++ vs ++ hi :: tail)
    (inc : ordered τ newLane)
    (t : Loc) (mt : t ∈ newLane) (outside : t ∉ vs) :
    t ∈ old ∧ (abscissa τ t ≤ abscissa τ lo ∨ abscissa τ hi ≤ abscissa τ t) := by
  rw [newSpan,List.mem_append,List.mem_append] at mt
  obtain ⟨left,right,_⟩ := List.pairwise_append.mp (show ordered τ ((pre ++ [lo]) ++ vs ++ hi :: tail)
    by rw [←newSpan];exact inc)
  obtain ⟨front,_,_⟩ := List.pairwise_append.mp left
  rcases mt with (left|middle)|last
  · refine ⟨?_,.inl ?_⟩
    · simp [oldSpan];simp at left;tauto
    rcases List.mem_append.mp left with first|eq
    · exact ((List.pairwise_append.mp front).2.2 _ first _ (by simp)).le
    rw [List.mem_singleton.mp eq]
  · exact (outside middle).elim
  refine ⟨?_,.inr ?_⟩
  · simp [oldSpan];simp at last;tauto
  rcases List.mem_cons.mp last with eq|past
  · rw [eq]
  exact ((List.pairwise_cons.mp right).1 _ past).le

set_option maxHeartbeats 600000 in
/-- Transfer the old bracket through the splice. Tests of the guards skip
the entire clipped run, including a run immediately next to another cut. -/
theorem PacketRun.transfer (packet : PacketRun τ newLane lo pivot hi vs c)
    (oldSpan : old = pre ++ lo :: pivot :: hi :: tail)
    (newSpan : newLane = (pre ++ [lo]) ++ vs ++ hi :: tail)
    (ord : ordered τ old) (inc : ordered τ newLane)
    (br : Bracket old c v w)
    (run : ∀ t ∈ old, t.shortcut = some c.addr ↔
      abscissa τ t ∈ Set.Ioo (abscissa τ v) (abscissa τ w))
    (left : v = pivot ↔ pivot.shortcut ≠ some c.addr ∧ hi.shortcut = some c.addr)
    (right : w = pivot ↔ pivot.shortcut ≠ some c.addr ∧ lo.shortcut = some c.addr) :
    Covers τ newLane c (fallback pivot (westGuard lo hi vs) v)
      (fallback pivot (eastGuard lo hi vs) w) := by
  obtain ⟨lp,ph,gap⟩ := oldGap oldSpan ord
  obtain ⟨first,last,boundR,boundL,_⟩ := gap_bounds newSpan inc
  obtain ⟨lw,westNe,final⟩ := west_guard (hi:=hi) first
  obtain ⟨re,eastNe,initial⟩ := east_guard (lo:=lo) last
  have mw : westGuard lo hi vs ∈ newLane := by rcases List.mem_cons.mp lw with e|e <;> simp [newSpan,e]
  have me : eastGuard lo hi vs ∈ newLane := by
    rcases List.mem_append.mp re with m|m
    · simp [newSpan,m]
    simp [newSpan,List.mem_singleton.mp m]
  have wl : abscissa τ lo ≤ abscissa τ (westGuard lo hi vs) := by
    rcases List.mem_cons.mp lw with e|m
    · rw [e]
    exact ((List.pairwise_cons.mp first).1 _ m).le
  have eh : abscissa τ (eastGuard lo hi vs) ≤ abscissa τ hi := by
    rcases List.mem_append.mp re with m|e
    · exact ((List.pairwise_append.mp last).2.2 _ m _ (by simp)).le
    rw [List.mem_singleton.mp e]
  have wh := boundR _ lw
  have le := boundL _ re
  have retain (q alt : Loc) (m : q ∈ old) (live : alt ∈ newLane) :
      fallback pivot alt q ∈ newLane := by
    by_cases e : q = pivot
    · simpa [fallback,e] using live
    rw [fallback,ite_eq_right e]
    simp [oldSpan,e] at m
    rcases m with m|m|m|m <;> simp [newSpan,m]
  have mv := retain _ _ br.left mw
  have mn := retain _ _ br.right me
  have ml : lo ∈ newLane := by simp [newSpan]
  have mh : hi ∈ newLane := by simp [newSpan]
  have mlo := run lo (by simp [oldSpan])
  have mhi := run hi (by simp [oldSpan])
  have center := run pivot (by simp [oldSpan])
  have neL : (fallback pivot (westGuard lo hi vs) v).shortcut ≠ some c.addr := by
    by_cases e : v = pivot
    · rw [fallback,ite_eq_left e]
      have off : lo.shortcut ≠ some c.addr := by
        intro hit
        have := (mlo.mp hit).1
        rw [e] at this
        exact lp.asymm this
      rcases westNe with eq|neq
      · rw [eq]; exact off
      rw [←(left.mp e).2];exact neq
    rw [fallback,ite_eq_right e];exact br.neLeft
  have neR : (fallback pivot (eastGuard lo hi vs) w).shortcut ≠ some c.addr := by
    by_cases e : w = pivot
    · rw [fallback,ite_eq_left e]
      have off : hi.shortcut ≠ some c.addr := by
        intro hit
        have := (mhi.mp hit).2
        rw [e] at this
        exact ph.asymm this
      rcases eastNe with eq|neq
      · rw [eq]; exact off
      rw [←(right.mp e).2];exact neq
    rw [fallback,ite_eq_right e];exact br.neRight
  refine ⟨mv,mn,neL,neR,inc,?_⟩
  intro t mt
  by_cases fresh : t ∈ vs
  · have lt := boundL _ (List.mem_append_left _ fresh)
    have th := boundR _ (List.mem_cons_of_mem lo fresh)
    by_cases p : pivot.shortcut = some c.addr
    · have vne : v ≠ pivot := fun e => (left.mp e).1 p
      have wne : w ≠ pivot := fun e => (right.mp e).1 p
      obtain ⟨vp,pw⟩ := center.mp p
      have vl := (gap v br.left vne).resolve_right (fun hv => (vp.trans ph).not_ge hv)
      have hw := (gap w br.right wne).resolve_left (fun hw => (lp.trans pw).not_ge hw)
      rw [fallback,fallback,ite_eq_right vne,ite_eq_right wne]
      exact iff_of_true (packet.retained p _ fresh) ⟨vl.trans_lt lt,th.trans_le hw⟩
    by_cases high : hi.shortcut = some c.addr
    · have e := left.mpr ⟨p,high⟩
      have hw := (mhi.mp high).2
      have diff : w ≠ pivot := by intro eq;rw [eq] at hw;exact ph.asymm hw
      rw [fallback,fallback,ite_eq_left e,ite_eq_right diff]
      rw [fallback,ite_eq_left e] at neL
      constructor
      · intro hit
        refine ⟨lt_of_not_ge ?_,th.trans hw⟩
        intro bad
        rcases bad.eq_or_lt with eq|below
        · have nd : (newLane.map (abscissa τ)).Nodup :=
            (List.pairwise_map.mpr inc : (newLane.map (abscissa τ)).Pairwise (· < ·)).imp
              (fun h => ne_of_lt h) |>.nodup
          exact neL ((List.inj_on_of_nodup_map nd mt mw eq) ▸ hit)
        exact neL (packet.convex _ mt _ mh _ mw hit high below wh)
      intro mid
      exact not_not.mp (fun fail => mid.1.not_ge (final _ fresh (by rwa [high])))
    by_cases low : lo.shortcut = some c.addr
    · have e := right.mpr ⟨p,low⟩
      have vl := (mlo.mp low).1
      have diff : v ≠ pivot := by intro eq;rw [eq] at vl;exact lp.asymm vl
      rw [fallback,fallback,ite_eq_left e,ite_eq_right diff]
      rw [fallback,ite_eq_left e] at neR
      constructor
      · intro hit
        refine ⟨vl.trans lt,lt_of_not_ge ?_⟩
        intro bad
        rcases bad.eq_or_lt with eq|above
        · have nd : (newLane.map (abscissa τ)).Nodup :=
            (List.pairwise_map.mpr inc : (newLane.map (abscissa τ)).Pairwise (· < ·)).imp
              (fun h => ne_of_lt h) |>.nodup
          exact neR ((List.inj_on_of_nodup_map nd me mt eq).symm ▸ hit)
        exact neR (packet.convex _ ml _ mt _ me low hit le above)
      intro mid
      exact not_not.mp (fun fail => mid.2.not_ge (initial _ fresh (by rwa [low])))
    have vne : v ≠ pivot := fun e => high (left.mp e).2
    have wne : w ≠ pivot := fun e => low (right.mp e).2
    rw [fallback,fallback,ite_eq_right vne,ite_eq_right wne]
    refine iff_of_false (fun hit => ?_) (fun mid => ?_)
    · exact p (((packet.localHit _ fresh hit).resolve_left low).resolve_right high)
    have vl := (gap v br.left vne).resolve_right (fun hv => (mid.1.trans th).not_ge hv)
    have hw := (gap w br.right wne).resolve_left (fun hw => (lt.trans mid.2).not_ge hw)
    exact p (center.mpr ⟨vl.trans_lt lp,ph.trans_le hw⟩)
  obtain ⟨m,outer⟩ := outsidePacket oldSpan newSpan inc t mt fresh
  rw [run _ m]
  simp only [Set.mem_Ioo,fallback]
  clear * - lp ph wl eh wh le outer
  split_ifs <;> grind only

end DCH.Unified.Merger.SpineFront
