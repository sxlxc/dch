module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.OpeningPaths
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete Cleanup
open scoped Classical

open PerturbCmp Filter Historical Overlay
variable {S V T : Finset Point} {H : Finset Shortcut} {tab : CandidateTable S}
    {a b : PointCertificate S V H} {e : SiteEnd S V H}
    {z : SiteData} {zs : List SiteData} {s : State} {f : Heap} {p q l r w : Word}
    {lane : List Loc}

/-- Recover both former endpoints from the same archived forward cell. -/
theorem OpenBand.former {τ : Params}
    (band : OpenBand τ T (.ordinary (.normal (.selected a) (.selected b))) z) :
    ∃ (i : Former a T (discretize T H) H) (j : Former b T (discretize T H) H),
      Tracks z.lo τ false i ∧ Tracks z.hi τ true j := by
  obtain ⟨_,_,_,shape,i,j,lo,hi⟩ := band
  rcases shape with eq | ⟨_,_,_,_,eq⟩
  · cases eq
    cases i with
    | selected _ i =>
      cases j with
      | selected _ j => exact ⟨i,j,lo.tracks,hi.tracks⟩
  cases eq

private theorem lost_exit {τ : Params} {i : Former a T (discretize T H) H}
    {j : Former b T (discretize T H) H} (lo : Tracks z.lo τ false i)
    (hi : Tracks z.hi τ true j) (inv : z.lo.kind = .inverted ∨ z.hi.kind = .inverted) :
    i.red = none ∨ j.blue = none := by
  rcases inv with h|h
  · cases i with
    | retains => cases lo.1.symm.trans h
    | inverted => exact .inl rfl
  cases j with
  | retains => cases hi.1.symm.trans h
  | inverted => exact .inr rfl

/-- At an inverted selected cell the previous coloring, the row ordering,
the uncolored pivot and the shrinking tests all follow from the opening.
Only the physical child cursors and their neighbor links are used to split. -/
theorem ProbeFrame.reopen_of_history (frame : ProbeFrame s lane z p q l r w f)
    (plain : z.owner = none) (sub : z.inner ⊆ lane) (len : z.keys.length = z.inner.length)
    (closed : z.closed = true) (inv : z.lo.kind = .inverted ∨ z.hi.kind = .inverted)
    {ls rs} (cur : Direct.Cursors (f.erase z.addr) l r ls rs)
    (inner : ∀ v ∈ z.inner, ∃ i j, ShadowNeighbors lane v (some i) (some j)) :
    ∀ᶠ τ in levels, ∀ {S V T : Finset Point} {H : Finset Shortcut} {tab : CandidateTable S}
      {a b : PointCertificate S V H} {e : SiteEnd S V H}
      (prior : Archived tab (.selected a) (.selected b)) (sound width)
      (rest : Sites tab (.selected b) e), ChainAt lane τ S →
      upperClosure T ⊆ upperClosure V →
      OpenBand τ T (.ordinary (.normal (.selected a) (.selected b))) z →
      OpeningHistory τ (.step (.forward _ _ prior sound width) rest) (z::zs) →
      ∃ c, ReopenInput s z p q l r w c f (ls.length + rs.length) := by
  have reads : Reads f lane z := frame.reads.mono (by
    intro i row lk
    rwa [Finmap.lookup_erase_ne (Finmap.mem_erase.mp (Finmap.mem_of_lookup_eq_some lk)).1] at lk)
  filter_upwards [former_oracle reads sub len] with τ oracle
  intro S V T H tab a b e prior sound width rest chain shrink band hist
  obtain ⟨i,j,lo,hi⟩ := band.former
  obtain ⟨points,stored,_⟩ := hist
  obtain ⟨old,tree,prev⟩ := stored closed
  obtain ⟨rows,ord,_,_⟩ := prior.valid
  have small := clippedRegion_mono shrink H
  obtain ⟨c,bits,test⟩ := oracle i j _ chain lo hi points rows.ordered
  have left := List.mem_map.mpr (rows.complete a.origin a.rays.vertex ⟨le_rfl,ord.1.le⟩)
  have right := List.mem_map.mpr (rows.complete b.origin b.rays.vertex ⟨ord.1.le,le_rfl⟩)
  refine ⟨c,closed,inv,⟨frame.cur,frame.closed,frame.zero,frame.tail,?_,frame.split,
    frame.detached,frame.head,test,cur.divide plain frame.opened frame.reads ?_⟩,
    inversion_free bits left right ord.2 (lost_exit lo hi inv) small⟩
  · rw [ite_eq_left closed]
    exact ⟨old,tree,ExactColors.replacement i j prev bits small⟩
  intro k x _ key
  have m := List.mem_of_mem_drop (List.mem_of_mem_head? key)
  obtain ⟨v,mv,hv⟩ := List.mem_map.mp (List.of_mem_zip m).2
  obtain ⟨a,b,adj⟩ := inner v mv
  exact ⟨v,b,a,hv.symm,adj⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase
