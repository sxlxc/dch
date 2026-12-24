module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Reopen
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
    {p q : PointCertificate S V K} {s : State} {f : Heap} {lane : List Loc}
    {i j l r w : Word} {n : ℕ}

/-- The geometry supplies both the shrinking color history and a witness
excluding the covered case of the hardware query. -/
theorem reopen_input (reads : Reads f lane z) (cur : saved s anchor = .ptr z.addr)
    (flags : saved s (arg 1) = {z with closed := true}.flags) (nil : saved s (arg 9) = .nil)
    (tail : saved s (arg 8) = w) (sp : Split s.heap z.storage f)
    (rows : Archive.Detached f z) (head : f.lookup z.addr = some (siteRow z i j l r))
    (sub : z.inner ⊆ lane) (len : z.keys.length = z.inner.length)
    (closed : z.closed = true) {old : ProtectedColoring z.entries.length}
    (tree : fastSplitter.closed z.handle z.entries old z.splitterPhi z.storage) :
    ∀ᶠ τ in levels, ∀ {S T V U : Finset Point} {G K : Finset Shortcut}
      {p q : PointCertificate S V K} (a : Former p T U G) (b : Former q T U G)
      (items : List (SiteInput S)), ChainAt lane τ S → Tracks z.lo τ false a →
      Tracks z.hi τ true b → items.map SiteInput.p = z.inner.map (Loc.eval τ) →
      items.Pairwise (fun u v => u.p.1 < v.p.1) →
      p.origin ∈ items.map SiteInput.p → q.origin ∈ items.map SiteInput.p →
      p.right.1 < q.left.1 → (a.red = none ∨ b.blue = none) →
      ExactColors (z:=z) items (some p.right) (some q.left) old →
      clippedRegion (upperClosure T) G ⊆ clippedRegion (upperClosure V) K →
      (∀ c, ExactColors (z:=z) items a.red b.blue c → CanDivide s z c f l r n) →
      Dispatch.action z = .reopen ∧ ∃ c, ExactColors (z:=z) items a.red b.blue c ∧
        ReopenInput s z i j l r w c f n := by
  filter_upwards [former_oracle reads sub len] with τ run
  intro S T V U G K p q a b items chain lo hi points ord left right sep lost hist shrink can
  obtain ⟨c,bits,oracle⟩ := run a b items chain lo hi points ord
  have inv : z.lo.kind = .inverted ∨ z.hi.kind = .inverted := by
    rcases lost with x|x
    · cases a with
      | retains => cases x
      | inverted => exact .inl lo.1
    cases b with
    | retains => cases x
    | inverted => exact .inr hi.1
  refine ⟨(inverted_dispatch inv).1 closed,c,bits,closed,inv,
    ⟨cur,flags,nil,tail,?_,sp,rows,head,oracle,can c bits⟩,
    inversion_free bits left right sep lost shrink⟩
  rw [ite_eq_left closed]
  exact ⟨old,tree,ExactColors.replacement a b hist bits shrink⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase
