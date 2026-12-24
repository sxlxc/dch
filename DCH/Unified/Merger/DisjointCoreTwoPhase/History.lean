module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ProbeBranch
public import DCH.Merger.ReopenInverted
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open Filter PerturbCmp
namespace ExactColors

variable {z : SiteData} {S V T U : Finset Point} {H K : Finset Shortcut}
    {rows : List (SiteInput S)} {p q : PointCertificate S V K}
    {old now : ProtectedColoring z.entries.length}

theorem shrink {a b : Option Point}
    (prev : ExactColors (z:=z) rows (some p.right) (some q.left) old)
    (current : ExactColors (z:=z) rows a b now)
    (red : ∀ v : SiteInput S, siteRed a v → rightShadowTest v.ray p.right)
    (blue : ∀ v : SiteInput S, siteBlue b v → leftShadowTest v.ray q.left) :
    old.Shrinks now := by
  have len := prev.1
  have tests (i : ℕ) (hi : i < rows.length) :
      (i+1 ≤ now.redEnd.val → i+1 ≤ old.redEnd.val) ∧
      (now.beforeBlue.val < i+1 → old.beforeBlue.val < i+1) := by
    have x := prev.2 i hi
    have y := current.2 i hi
    simp only [ProtectedColoring.inspect,Prod.mk.injEq,decide_eq_decide] at x y
    constructor
    · intro h
      apply x.1.mpr
      exact ⟨p.right,rfl,red _ (y.1.mp h)⟩
    intro h
    apply x.2.mpr
    exact ⟨q.left,rfl,blue _ (y.2.mp h)⟩
  have rn := now.redEnd.isLt
  have bo := old.beforeBlue.isLt
  constructor
  · by_contra! bad
    have := (tests old.redEnd.val (by omega)).1 (by omega)
    omega
  by_contra! bad
  have := (tests now.beforeBlue.val (by omega)).2 (by omega)
  omega

theorem replacement (a : Former p T U H) (b : Former q T U H)
    (prev : ExactColors (z:=z) rows (some p.right) (some q.left) old)
    (current : ExactColors (z:=z) rows a.red b.blue now)
    (shrunk : clippedRegion (upperClosure T) H ⊆ clippedRegion (upperClosure V) K) :
    old.Shrinks now :=
  shrink prev current (fun v => a.red_shrinks v shrunk) (fun v => b.blue_shrinks v shrunk)

end ExactColors

variable {z : SiteData} {s : State} {f : Heap} {lane : List Loc}

theorem retainedProbe_runs (reads : Reads f lane z)
    (cur : saved s anchor = .ptr z.addr)
    (flags : saved s (arg 1) = {z with closed := true}.flags) (nil : saved s (arg 9) = .nil)
    (sp : Split s.heap z.storage f) (head : Archive.Detached f z)
    (sub : z.inner ⊆ lane) (len : z.keys.length = z.inner.length)
    (closed : z.closed = true) {old : ProtectedColoring z.entries.length}
    (tree : fastSplitter.closed (s.reg (port 0)) z.entries old z.splitterPhi z.storage) :
    ∀ᶠ τ in levels, ∀ {S T V : Finset Point} {H K : Finset Shortcut}
      (p q : PointCertificate S V K) (a b : PointCertificate S T H)
      (items : List (SiteInput S)), ChainAt lane τ S →
      z.lo.matches τ false (.selected a) → z.hi.matches τ true (.selected b) →
      items.map SiteInput.p = z.inner.map (Loc.eval τ) →
      items.Pairwise (fun u v => u.p.1 < v.p.1) →
      ExactColors (z:=z) items (some p.right) (some q.left) old →
      p.origin = a.origin → q.origin = b.origin →
      clippedRegion (upperClosure T) H ⊆ clippedRegion (upperClosure V) K →
      ∃ t w c, (probeTransition z.closed).Runs s t w
        (s.size+1+fastSplitter.C*(1+z.entries.length)) ∧ saved t = saved s ∧
        ExactColors (z:=z) items (some a.right) (some b.left) c ∧ ProbeResult s t z c f w := by
  filter_upwards [pendingProbe_runs reads cur flags nil sp head sub len] with τ run
  intro S T V H K p q a b items chain lo hi points ord hist pa qb shrink
  apply run (.selected a) (.selected b) items chain lo hi points ord
  intro c bits
  rw [atTree,ite_eq_left closed]
  exact ⟨old,tree,ExactColors.replacement (U:=T) (.retains a pa) (.retains b qb)
    hist bits shrink⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase
