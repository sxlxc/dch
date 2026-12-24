module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseMissing
import Mathlib.Tactic


@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}



/-- A point is excluded from the left precisely when it is at or before
the left marker, or lies under a cut containing that marker. -/
def BlockedLeft (m : MarkerGap S T H) (y : ℝ) : Prop :=
  y ≤ m.lo.1 ∨ ∃ w ∈ H, m.lo.1 ∈ w.extent (upperClosure T) ∧ y ∈ w.extent (upperClosure T)

def BlockedRight (m : MarkerGap S T H) (y : ℝ) : Prop :=
  m.hi.1 ≤ y ∨ ∃ w ∈ H, m.hi.1 ∈ w.extent (upperClosure T) ∧ y ∈ w.extent (upperClosure T)

theorem BlockedLeft.lower {y z : ℝ} (b : BlockedLeft gap y) (e : z ≤ y) :
    BlockedLeft gap z := by
  rcases le_or_gt z gap.lo.1 with l|l
  · exact .inl l
  obtain ⟨w,m,a,k⟩ := b.resolve_left (l.trans_le e).not_ge
  exact .inr ⟨w,m,a,(extent_ord w).out a k ⟨l.le,e⟩⟩

theorem BlockedRight.upper {y z : ℝ} (b : BlockedRight gap y) (e : y ≤ z) :
    BlockedRight gap z := by
  rcases le_or_gt gap.hi.1 z with l|l
  · exact .inl l
  obtain ⟨w,m,a,k⟩ := b.resolve_left (e.trans_lt l).not_ge
  exact .inr ⟨w,m,a,(extent_ord w).out k a ⟨e,l.le⟩⟩

theorem eligible_iff {z : Point} :
    z ∈ gap.eligible (protectedCuts gap) ↔
      z ∈ upperVertices T ∧ ¬ BlockedLeft gap z.1 ∧ ¬ BlockedRight gap z.1 := by
  simp only [eligible,List.mem_filter,mem_vertices,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨v,lo,hi⟩,off⟩
    refine ⟨v,?_,?_⟩
    · rintro (le|⟨w,m,l,k⟩)
      · exact lo.not_ge le
      exact off w (Finset.mem_filter.mpr ⟨m,fun sub => (lt_irrefl _ (sub l).1)⟩) k
    rintro (le|⟨w,m,l,k⟩)
    · exact hi.not_ge le
    exact off w (Finset.mem_filter.mpr ⟨m,fun sub => (lt_irrefl _ (sub l).2)⟩) k
  rintro ⟨v,l,r⟩
  have lo := lt_of_not_ge (fun e : z.1 ≤ gap.lo.1 => l (.inl e))
  have hi := lt_of_not_ge (fun e : gap.hi.1 ≤ z.1 => r (.inl e))
  refine ⟨⟨v,lo,hi⟩,?_⟩
  intro w mw m
  obtain ⟨old,off⟩ := Finset.mem_filter.mp mw
  apply off
  intro u mu
  exact ⟨lt_of_not_ge fun e => l (.inr ⟨w,old,(extent_ord w).out mu m ⟨e,lo.le⟩,m⟩),
    lt_of_not_ge fun e => r (.inr ⟨w,old,(extent_ord w).out m mu ⟨hi.le,e⟩,m⟩)⟩

structure Strip (gap : MarkerGap S T H) (τ : Params) (lane pre run tail : List Loc) : Prop where
  span : lane = pre ++ run ++ tail
  left : ∀ v ∈ pre, BlockedLeft gap (v.eval τ).1
  center : ∀ v ∈ run, ¬ BlockedLeft gap (v.eval τ).1 ∧ ¬ BlockedRight gap (v.eval τ).1
  right : ∀ v ∈ tail, BlockedRight gap (v.eval τ).1

theorem strip_exists (gap : MarkerGap S T H) (τ : Params)
    (lane : List Loc) (sorted : lane.Pairwise (fun p q => (p.eval τ).1 < (q.eval τ).1)) :
    ∃ pre run tail, Strip gap τ lane pre run tail := by
  induction lane with
  | nil => exact ⟨[],[],[],rfl,by simp,by simp,by simp⟩
  | cons v vs ih =>
    obtain ⟨lt,rest⟩ := List.pairwise_cons.mp sorted
    by_cases l : BlockedLeft gap (v.eval τ).1
    · obtain ⟨pre,run,tail,rfl,b,c,d⟩ := ih rest
      exact ⟨v::pre,run,tail,rfl,List.forall_mem_cons.mpr ⟨l,b⟩,c,d⟩
    by_cases r : BlockedRight gap (v.eval τ).1
    · refine ⟨[],[],v::vs,rfl,by simp,by simp,?_⟩
      intro z mz
      rcases List.mem_cons.mp mz with rfl|m
      · exact r
      exact r.upper (lt z m).le
    obtain ⟨pre,run,tail,rfl,b,c,d⟩ := ih rest
    have nil : pre = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro z mz
      exact l ((b _ mz).lower (lt _ (by simp [mz])).le)
    subst pre
    exact ⟨[],v::run,tail,rfl,b,List.forall_mem_cons.mpr ⟨⟨l,r⟩,c⟩,d⟩

theorem Strip.value (s : Strip gap τ xs pre vs tail)
    (lane : xs.map (Loc.eval τ) = UpperChain T) :
    gap.eligible (protectedCuts gap) = vs.map (Loc.eval τ) := by
  have ordered := upperChain_increasing T
  have sorted : (vs.map (Loc.eval τ)).Pairwise (fun p q => p.1 < q.1) := by
    rw [←lane,s.span,List.map_append,List.map_append] at ordered
    exact (List.pairwise_append.mp (List.pairwise_append.mp ordered).1).2.1
  have elig : (gap.eligible (protectedCuts gap)).Pairwise (fun p q => p.1 < q.1) :=
    (ordered.filter _).filter _
  have uniq {zs : List Point} (sort : zs.Pairwise (fun p q => p.1 < q.1)) :
      zs.Nodup := sort.imp (fun h e => h.ne (congrArg Prod.fst e))
  refine ((List.perm_ext_iff_of_nodup (uniq elig) (uniq sorted)).mpr ?_).eq_of_pairwise
    (fun _ _ _ _ a b => (a.asymm b).elim) elig sorted
  intro p
  rw [eligible_iff,←mem_upperChain,←lane,s.span]
  constructor
  · rintro ⟨m,nl,nr⟩
    rw [List.map_append,List.map_append] at m
    rcases List.mem_append.mp m with m|m
    · rcases List.mem_append.mp m with m|m
      · obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
        exact (nl (s.left v mv)).elim
      exact m
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
    exact (nr (s.right v mv)).elim
  intro m
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
  exact ⟨List.mem_map_of_mem (by simp [mv]),s.center _ mv⟩

theorem Tracked.split {J : Inputs} (track : Tracked x J τ d) (legal : J.Legal)
    (gap : MarkerGap (J.side (!d)).toFinset (J.side d).toFinset (x.family τ d)) :
    ∃ pre vs tail, Strip gap τ (x.lane d) pre vs tail ∧
      gap.eligible (protectedCuts gap) = vs.map (Loc.eval τ) := by
  have lane := track.source.trans (legal.side_canonical _)
  have ordered := upperChain_increasing (J.side d).toFinset
  rw [←lane,List.pairwise_map] at ordered
  obtain ⟨us,zs,ws,s⟩ := strip_exists gap τ (x.lane d) ordered
  exact ⟨us,zs,ws,s,s.value lane⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
