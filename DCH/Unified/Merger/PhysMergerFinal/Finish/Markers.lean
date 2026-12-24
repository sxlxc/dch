module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RetireTips
import all DCH.Unified.Merger.SymbolicCreate
import Mathlib.Tactic

/-! Symbolic renewal can keep a cut only if the actual guard scan finds
a marker between its two limits. New definitions always come from the
input list of vertices. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Start
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out} {z : SiteData}
  {east : Bool} {value : Word}


open DisjointCoreBack MergerBands SymbolicCreate MarkerGap
variable {y : Data} {τ : Params} {U : Renew.Window} {g : SymCutGuard}
  {guards : List SymCutGuard} {markers : List TaggedPoint}

private theorem read_head {a : TaggedPoint → Bool} {m : TaggedPoint} {xs ys : List TaggedPoint}
    (eq : (readWhile a xs).rest = m::ys) : a m = false := by
  induction xs with
  | nil => contradiction
  | cons p xs ih =>
    simp only [readWhile] at eq
    split at eq
    · exact ih eq
    next h =>
      obtain rfl := (List.cons.inj eq).1
      exact Bool.eq_false_iff.mpr h

private theorem touched {a b : TaggedPoint → Bool} {xs : List TaggedPoint}
    (hit : (readWhile b (readWhile a xs).rest).taken.isEmpty ≠ true) :
    ∃ m ∈ xs, a m = false ∧ b m = true := by
  cases eq : (readWhile a xs).rest with
  | nil => rw [eq] at hit;contradiction
  | cons m ys =>
    have mem := readWhile_rest_subset a xs (a:=m) (by rw [eq];exact List.mem_cons_self)
    refine ⟨m,mem,read_head eq,?_⟩
    rw [eq,readWhile] at hit
    split at hit
    · assumption
    contradiction

theorem saved_marker (saved : g ∈ (symGuardScan guards markers).1) :
    ∃ m ∈ markers, symLtX (.point m) g.lo = false ∧ symLeX (.point m) g.hi = true := by
  induction guards generalizing markers with
  | nil => contradiction
  | cons k rest ih =>
    let pre := readWhile (fun p => symLtX (.point p) k.lo) markers
    let mid := readWhile (fun p => symLeX (.point p) k.hi) pre.rest
    have tail (m : g ∈ (symGuardScan rest mid.rest).1) :
        ∃ m ∈ markers, symLtX (.point m) g.lo = false ∧ symLeX (.point m) g.hi = true := by
      obtain ⟨q,mq,ok⟩ := ih m
      exact ⟨q,readWhile_rest_subset _ _ (readWhile_rest_subset _ _ mq),ok⟩
    simp only [symGuardScan] at saved
    split at saved
    · exact tail saved
    next hit =>
      rcases List.mem_cons.mp saved with eq|later
      · rw [eq]
        exact touched hit
      exact tail later

private theorem birth {c : SymShortcut} {vs : List TaggedPoint} (m : symCutRun vs = some c) :
    c.left ∈ vs ∧ c.right ∈ vs := by
  unfold symCutRun at m
  split at m
  · dsimp only at m
    split at m
    · cases Option.some.inj m
      exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.getLast_mem _))⟩
    contradiction
  contradiction

theorem gap_birth {c : SymShortcut} {vs : List TaggedPoint} {gs : List SymGap}
    (m : c ∈ symGapScan gs vs) : c.left ∈ vs ∧ c.right ∈ vs := by
  induction gs generalizing vs with
  | nil => contradiction
  | cons g gs ih =>
    simp only [symGapScan,List.mem_append] at m
    rcases m with new_|old
    · obtain ⟨l,r⟩ := birth (Option.mem_toList.mp new_)
      exact ⟨readWhile_rest_subset _ _ (readWhile_taken_subset _ _ l),
        readWhile_rest_subset _ _ (readWhile_taken_subset _ _ r)⟩
    obtain ⟨l,r⟩ := ih old
    exact ⟨readWhile_rest_subset _ _ (readWhile_rest_subset _ _ l),
      readWhile_rest_subset _ _ (readWhile_rest_subset _ _ r)⟩

theorem new_vertex {c : SymShortcut} (m : c ∈ U.result.2) :
    c.left ∈ U.vertices ∧ c.right ∈ U.vertices := by
  unfold Renew.Window.result symCreate at m
  obtain ⟨l,r⟩ := gap_birth m
  exact ⟨symGuardScan_free_subset _ _ l,symGuardScan_free_subset _ _ r⟩

def Avoids (p : TaggedPoint) (c : SymShortcut) : Prop := c.left ≠ p ∧ c.right ≠ p

def Unmarked (p : TaggedPoint) (U : Renew.Window) : Prop :=
  ∀ g ∈ U.guards, ¬ Avoids p g.cut → ∀ m ∈ U.markers,
    symLtX (.point m) g.lo = true ∨ symLeX (.point m) g.hi = false

theorem retire_scan (band : Band U y τ (painted τ J G) b)
    (outside : ∀ c ∈ band.exterior, Avoids w.a.pivot.point c)
    (unmarked : Unmarked w.a.pivot.point U)
    (vertices : w.a.pivot.point ∉ U.vertices) : Retired w y := by
  intro c mc
  have all := band.cuts.mem_iff.mp (List.mem_map_of_mem (f:=Cut.symbolic) mc)
  rcases List.mem_append.mp all with ext|local_
  · exact outside _ ext
  rcases List.mem_append.mp local_ with keep|new_
  · obtain ⟨g,mg,eq⟩ := List.mem_map.mp keep
    change Avoids w.a.pivot.point c.symbolic
    rw [←eq]
    by_contra bad
    obtain ⟨m,mm,lo,hi⟩ := saved_marker mg
    rcases unmarked g (symGuardScan_hit_subset _ _ mg) bad m mm with a|a
    · rw [a] at lo;contradiction
    rw [a] at hi;contradiction
  obtain ⟨l,r⟩ := new_vertex new_
  exact ⟨fun eq => vertices (eq ▸ l),fun eq => vertices (eq ▸ r)⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish
