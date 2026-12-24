module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.OpeningPaths
public import DCH.Unified.Merger.DisjointCoreTwoPhase.HeaderLayout
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap)
open Historical Overlay PerturbCmp Direct
open scoped Classical

variable {S T V : Finset Point} {H D : Finset Shortcut} {x : Data} {b : Bool}
    {f g : Heap} {z : SiteData} {band : SiteBand S V H} {τ : Params}

private theorem band_range {tab : CandidateTable S} {p q : SiteEnd S V H} (a : Sites tab p q)
    (m : band ∈ a.bands) : band.lo ∈ Set.Icc p.point.1 q.point.1 := by
  induction a with
  | done => cases m
  | @step p q r c tail ih =>
    rcases List.mem_cons.mp m with eq|m
    · have h : c.band.lo = p.point.1 := by cases c <;> rfl
      rw [eq,h]
      exact ⟨le_rfl,c.width.le.trans tail.order⟩
    exact ⟨c.width.le.trans (ih m).1,(ih m).2⟩

theorem ArchiveWindow.band_span (w : ArchiveWindow S V T H D) (m : band ∈ w.part.live.bands) :
    InnerSpan (UpperChain T) band.lo := by
  obtain ⟨lo,hi⟩ := band_range w.part.live m
  exact (w.domains _ ⟨w.part.before.order.trans lo,hi.trans w.part.after.order⟩).2

theorem openingSlice_nonempty (chain : ChainAt (x.lane b) τ T) {lo hi : ℝ}
    (span : InnerSpan (UpperChain T) lo) :
    (openingSlice T (x.lane b) lo hi).2.1 ≠ [] := by
  let w := sharpWindow (UpperChain T) (upperChain_increasing T) lo hi
  obtain ⟨p,mem,lt⟩ := span.2
  have lefts (L : List Point) : (edges L).map Edge.l = L := by
    induction L using edges.induct <;> simp_all [edges]
  rw [← lefts (UpperChain T)] at mem
  obtain ⟨e,m,rfl⟩ := List.mem_map.mp mem
  have good := (edges_ordered (upperChain_increasing T)).1 _ m
  have ne : e ∉ w.before := by
    intro h
    have bad := w.left e h
    rcases good with he|he
    · exact (lt.asymm (he.trans bad))
    rw [he] at lt
    exact lt.asymm bad
  rw [w.split,List.mem_append,List.mem_append] at m
  have nz : 0 < w.middle.length ∨ 0 < w.after.length :=
    ((or_assoc.mp m).resolve_left ne).imp (fun h => List.length_pos_of_mem h)
      (fun h => List.length_pos_of_mem h)
  have size := congrArg List.length w.split
  have len := congrArg List.length chain.order
  simp only [edges_length,List.length_append,List.length_map] at size len
  change ((x.lane b).drop w.before.length |>.take (w.middle.length+1)) ≠ []
  intro empty
  have eq := congrArg List.length empty
  rw [List.length_take,List.length_drop,List.length_nil] at eq
  omega

theorem Direct.interval_cursors {pre vs post : List Loc} (live : Live x f b)
    (eq : x.lane b = pre ++ vs ++ post) (ne : vs ≠ []) :
    ∃ ls rs, Cursors f (first (vs ++ post)) (last (pre ++ vs)) ls rs ∧
      ls.length + 1 = vs.length ∧ rs.length + 1 = vs.length := by
  cases vs with
  | nil => contradiction
  | cons u tail =>
    induction tail using List.reverseRecOn with
    | nil =>
      have e : last (pre ++ [u]) = .ptr u.addr := by
        simp [last,List.getLast?_append,DCH.Unified.JoinDelete.optPtr]
      rw [e]
      exact ⟨[],[],singleton ..,rfl,rfl⟩
    | append_singleton mid v _ =>
      have h : x.lane b = pre ++ u :: (mid ++ v :: post) := by simpa using eq
      have e : last (pre ++ u :: (mid ++ [v])) = .ptr v.addr := by
        rw [← List.cons_append,← List.append_assoc]
        simp only [last,List.map_append,List.map_singleton,List.getLast?_append,
          List.getLast?_singleton,Option.some_or]; rfl
      rw [e]
      exact ⟨_,_,cursors live h,by simp [points],by simp [points]⟩

theorem OpeningStops.bracket (stops : OpeningStops g (x.lane b) T band z)
    (chain : ChainAt (x.lane b) τ T) (span : InnerSpan (UpperChain T) band.lo)
    (live : Live x f b) (lo : z.lo.kind ≠ .inverted) (hi : z.hi.kind ≠ .inverted) :
    ∃ ls rs, Cursors f (field g z.addr 7) (field g z.addr 8) ls rs ∧
      ls.length = rs.length := by
  have eq := openingSlice_partition T (x.lane b) band.lo band.hi
  have ne := openingSlice_nonempty (hi:=band.hi) chain span
  unfold OpeningStops at stops
  generalize openingSlice T (x.lane b) band.lo band.hi = triple at eq ne stops
  obtain ⟨pre,vs,post⟩ := triple
  obtain ⟨ls,rs,cur,a,c⟩ := interval_cursors (vs:=vs) live eq ne
  have l : field g z.addr 7 = first (vs ++ post) := (stops false lo).1
  have r : field g z.addr 8 = last (pre ++ vs) := (stops true hi).1
  rw [l,r]
  exact ⟨_,_,cur,Nat.succ.inj (a.trans c.symm)⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase
