module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Probe
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open Filter PerturbCmp

variable {S : Finset Point} {red blue : Option Point} {rows : List (SiteInput S)}
  {s t : State} {z : SiteData} {c : ProtectedColoring z.entries.length} {f : Heap} {w : ℕ}

theorem ExactColors.free (bits : ExactColors (z:=z) rows red blue c)
    (i : ℕ) (hi : i < rows.length) :
    c.Uncolored (i+1) ↔ ¬siteRed red rows[i] ∧ ¬siteBlue blue rows[i] := by
  have eq := bits.2 i hi
  simp only [ProtectedColoring.inspect,Prod.mk.injEq,decide_eq_decide] at eq
  unfold ProtectedColoring.Uncolored
  grind

/-- The hardware value in port 3 is the cache of the uncolored row itself. -/
theorem ProbeResult.geometric (reply : ProbeResult s t z c f w)
    (bits : ExactColors (z:=z) rows red blue c) :
    ((∀ i (hi : i < rows.length), siteRed red rows[i] ∨ siteBlue blue rows[i]) ∧
      ∃ root q h, let y := Archive.suspend z root q h
        fastSplitter.closed root z.entries c q h ∧
        t.heap.lookup y.addr = some (siteRow y (saved s (arg 2)) (saved s (arg 3)))) ∨
    (z.addr ∉ t.heap ∧ ∃ i, ∃ hi : i < rows.length, ∃ hj : i < z.inner.length,
      ¬siteRed red rows[i] ∧ ¬siteBlue blue rows[i] ∧ t.reg (port 3) = .ptr z.inner[i].cache) := by
  rcases reply with ⟨all,root,q,h,tree,_,head,_⟩|⟨gone,i,x,l,r,p,q,hit,_,first,_,val,_⟩
  · refine .inl ⟨fun i hi => ?_,root,q,h,tree,head⟩
    by_contra! missed
    exact all _ ((bits.free i hi).mpr missed)
  obtain ⟨lo,hi⟩ := hit.real
  cases i with
  | zero => omega
  | succ i =>
    have idx : i < rows.length := by rw [bits.1];omega
    have size : i < z.inner.length := by
      simp only [SiteData.entries,List.length_zip,List.length_map] at hi
      omega
    have atKey : z.entries[i]? = some x := by simpa [List.head?_drop] using first
    rw [List.getElem?_eq_getElem (by omega)] at atKey
    obtain rfl := Option.some.inj atKey
    obtain ⟨a,b⟩ := (bits.free i idx).mp hit
    exact .inr ⟨gone,i,idx,size,a,b,by rw [val];simp [SiteData.entries]⟩

theorem pendingProbe_runs {lane : List Loc} (reads : Reads f lane z)
    (cur : saved s anchor = .ptr z.addr)
    (flags : saved s (arg 1) = {z with closed := true}.flags) (nil : saved s (arg 9) = .nil)
    (sp : Split s.heap z.storage f) (head : Archive.Detached f z)
    (sub : z.inner ⊆ lane) (len : z.keys.length = z.inner.length) :
    ∀ᶠ τ in levels, ∀ {S T : Finset Point} {G : Finset Shortcut} (l d : SiteEnd S T G)
      (items : List (SiteInput S)), ChainAt lane τ S → z.lo.matches τ false l →
      z.hi.matches τ true d → items.map SiteInput.p = z.inner.map (Loc.eval τ) →
      items.Pairwise (fun u v => u.p.1 < v.p.1) →
      (∀ c, ExactColors (z:=z) items l.redExit d.blueExit c → atTree s z c) →
      ∃ t w c, (probeTransition z.closed).Runs s t w
        (s.size+1+fastSplitter.C*(1+z.entries.length)) ∧ saved t = saved s ∧
        ExactColors (z:=z) items l.redExit d.blueExit c ∧ ProbeResult s t z c f w := by
  filter_upwards [pending_colors reads sub len] with τ ok
  intro S T G l d items chain left right eq ord tree
  obtain ⟨c,bits,oracle⟩ := ok l d items chain left right eq ord
  obtain ⟨t,w,run,save,out⟩ := probeTransition_runs cur flags nil (tree _ bits) sp head oracle
  exact ⟨t,w,c,run,save,bits,out⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase
