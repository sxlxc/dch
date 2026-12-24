module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ProbeFrame
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap)
open SplitterFast (fastSplitter)
open Dispatch Fusion Filter PerturbCmp
open scoped Classical

variable {s u : State} {d : WindowData} {J : Inputs} {G : Finset Point}
    {old : ℕ} {xs : List SiteData} {z : SiteData} {p q l r w : Word} {f : Heap}

theorem OpenedSite.ordered {lane τ S} (site : OpenedSite s lane z)
    (chain : ChainAt (lane z.polarity) τ S) (items : List (SiteInput S))
    (points : items.map SiteInput.p = z.inner.map (Loc.eval τ)) :
    items.Pairwise (fun a b => a.p.1 < b.p.1) := by
  have ord := upperChain_increasing S
  rw [← chain.order] at ord
  have sub := ord.sublist (site.inner.map (Loc.eval τ))
  rw [← points,List.pairwise_map] at sub
  exact sub

/-- The opened rows determine the frame and the shadow oracle.
The endpoint certificates, shrinkage of a closed coloring, and the two
directed child paths are still required by the geometric query. -/
theorem OpenedFrame.probe_ready (input : OpenedFrame s d J G old (z::xs)) :
    ∃ p q l r w f, w = front (xs.map SiteData.addr) ∧
      s.heap.lookup z.addr = some (siteRow z p q l r w) ∧
      ∀ u, Popped (Phase.ready s w) u z p q l r w →
      ∀ᶠ τ in levels, ∀ {S T : Finset Point} {H : Finset Shortcut}
        (a b : SiteEnd S T H) (items : List (SiteInput S)),
        S = ((painted τ J G).side z.polarity).toFinset →
        z.lo.matches τ false a → z.hi.matches τ true b →
        items.map SiteInput.p = z.inner.map (Loc.eval τ) →
        ∃ c, ExactColors (z:=z) items a.redExit b.blueExit c ∧ (
          (z.closed = true → ∀ prev, fastSplitter.closed z.handle z.entries prev z.splitterPhi
            z.storage → prev.Shrinks c) →
          ∀ ls rs, Direct.Cursors (f.erase z.addr) l r ls rs →
          (∀ v ∈ z.inner, ∃ i j, ShadowNeighbors (d.lane z.polarity) v (some i) (some j)) →
          ProbeInput u z p q l r w c f (ls.length + rs.length)) := by
  obtain ⟨p,q,l,r,w,f,eq,row,frame⟩ := input.probe_frame
  refine ⟨p,q,l,r,w,f,eq,row,?_⟩
  intro u pop
  have data := frame u pop
  have site := input.sites z List.mem_cons_self
  have reads : Reads f (d.lane z.polarity) z := data.reads.mono (by
    intro i row lk
    rwa [Finmap.lookup_erase_ne (Finmap.mem_erase.mp (Finmap.mem_of_lookup_eq_some lk)).1] at lk)
  filter_upwards [input.chains,pending_colors reads site.inner.subset site.length] with τ chains query
  intro S T H a b items eqS lo hi points
  have chain : ChainAt (d.lane z.polarity) τ S := eqS.symm ▸ chains _
  obtain ⟨c,bits,oracle⟩ := query a b items chain lo hi points (site.ordered chain items points)
  refine ⟨c,bits,?_⟩
  intro shrink ls rs cursors inner
  refine ⟨data.cur,data.closed,data.zero,data.tail,?_,data.split,data.detached,data.head,oracle,
    cursors.divide site.plain data.opened data.reads ?_⟩
  · have tree := data.tree
    split at tree
    next h =>
      obtain ⟨prev,stored⟩ := tree
      rw [ite_eq_left h]
      exact ⟨prev,stored,shrink h prev stored⟩
    next h => rwa [ite_eq_right h]
  intro i x _ key
  have m := List.mem_of_mem_drop (List.mem_of_mem_head? key)
  obtain ⟨v,mv,hv⟩ := List.mem_map.mp (List.of_mem_zip m).2
  obtain ⟨a,b,adj⟩ := inner v mv
  exact ⟨v,b,a,hv.symm,adj⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase
