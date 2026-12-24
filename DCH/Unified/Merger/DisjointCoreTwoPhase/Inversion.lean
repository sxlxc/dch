module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Former
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open Filter PerturbCmp Overlay

variable {z : SiteData} {S T U V : Finset Point} {G K : Finset Shortcut}
    {p q : PointCertificate S V K} {a : Former p T U G} {b : Former q T U G}
    {items : List (SiteInput S)} {s : State} {f : Heap} {lane : List Loc}

theorem inversion_free {now : ProtectedColoring z.entries.length}
    (bits : ExactColors (z:=z) items a.red b.blue now)
    (left : p.origin ∈ items.map SiteInput.p) (right : q.origin ∈ items.map SiteInput.p)
    (sep : p.right.1 < q.left.1) (lost : a.red = none ∨ b.blue = none)
    (shrunk : clippedRegion (upperClosure T) G ⊆ clippedRegion (upperClosure V) K) :
    ∃ i, now.Uncolored i := by
  rcases lost with red|blue
  · obtain ⟨v,m,pt⟩ := List.mem_map.mp left
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
    refine ⟨i+1,(bits.free i hi).mpr ⟨by simp [red,siteRed],?_⟩⟩
    intro h
    have test := b.blue_shrinks _ shrunk h
    have eq := (items[i].ray.directions_congr p.rays pt).2
    have was : leftShadowTest p.rays q.left := by simpa only [leftShadowTest,pt,eq] using test
    exact sep.not_ge ((leftTest_iff p q).mp was)
  obtain ⟨v,m,pt⟩ := List.mem_map.mp right
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  refine ⟨i+1,(bits.free i hi).mpr ⟨?_,by simp [blue,siteBlue]⟩⟩
  intro h
  have test := a.red_shrinks _ shrunk h
  have eq := (items[i].ray.directions_congr q.rays pt).1
  have was : rightShadowTest q.rays p.right := by simpa only [rightShadowTest,pt,eq] using test
  exact sep.not_ge ((rightTest_iff p q).mp was)

/-- Query a suspended splitter after loss of a selected endpoint. The
hardware cannot take its pause branch, even if the surviving ray moved. -/
theorem reopenProbe_runs (reads : Reads f lane z) (cur : saved s anchor = .ptr z.addr)
    (flags : saved s (arg 1) = {z with closed := true}.flags) (nil : saved s (arg 9) = .nil)
    (sp : Split s.heap z.storage f) (head : Archive.Detached f z)
    (sub : z.inner ⊆ lane) (len : z.keys.length = z.inner.length)
    (closed : z.closed = true) {old : ProtectedColoring z.entries.length}
    (tree : fastSplitter.closed (s.reg (port 0)) z.entries old z.splitterPhi z.storage) :
    ∀ᶠ τ in levels, ∀ {S T V U : Finset Point} {G K : Finset Shortcut}
      {p q : PointCertificate S V K} (a : Former p T U G) (b : Former q T U G)
      (items : List (SiteInput S)), ChainAt lane τ S → Tracks z.lo τ false a →
      Tracks z.hi τ true b → items.map SiteInput.p = z.inner.map (Loc.eval τ) →
      items.Pairwise (fun u v => u.p.1 < v.p.1) →
      p.origin ∈ items.map SiteInput.p → q.origin ∈ items.map SiteInput.p →
      p.right.1 < q.left.1 → (a.red = none ∨ b.blue = none) →
      ExactColors (z:=z) items (some p.right) (some q.left) old →
      clippedRegion (upperClosure T) G ⊆ clippedRegion (upperClosure V) K →
      ∃ t w c, (probeTransition z.closed).Runs s t w
        (s.size+1+fastSplitter.C*(1+z.entries.length)) ∧ saved t = saved s ∧
        ExactColors (z:=z) items a.red b.blue c ∧ ProbeResult s t z c f w ∧
        z.addr ∉ t.heap ∧ ∃ i, ∃ hi : i < items.length, ∃ hj : i < z.inner.length,
          ¬siteRed a.red items[i] ∧ ¬siteBlue b.blue items[i] ∧
          t.reg (port 3) = .ptr z.inner[i].cache := by
  filter_upwards [former_oracle reads sub len] with τ run
  intro S T V U G K p q a b items chain lo hi points ord left right sep lost hist shrink
  obtain ⟨c,bits,oracle⟩ := run a b items chain lo hi points ord
  have rep : atTree s z c := by
    rw [atTree,ite_eq_left closed]
    exact ⟨old,tree,ExactColors.replacement a b hist bits shrink⟩
  obtain ⟨t,w,go,k,out⟩ := probeTransition_runs cur flags nil rep sp head oracle
  refine ⟨t,w,c,go,k,bits,out,?_⟩
  rcases out.geometric bits with ⟨all,_⟩ | split
  · obtain ⟨i,free⟩ := inversion_free bits left right sep lost shrink
    have range := free.real
    have len := bits.1
    cases i with
    | zero => omega
    | succ i =>
      have hi : i < items.length := by omega
      have neg := (bits.free i hi).mp free
      exact ((all i hi).elim neg.1 neg.2).elim
  exact split

end DCH.Unified.Merger.DisjointCoreTwoPhase
