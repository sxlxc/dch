module
public import DCH.Unified.Merger.PhysMergerFinal.Trim.Any
public import DCH.Unified.Merger.TwoPhaseEngine.StampTransfer
import Mathlib.Tactic

/-! A trim removes one shadow. The opposite guard stays valid because
the retained prefix or suffix uses the same rays at the surviving vertices. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Trim
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap)
open PerturbCmp Overlay TwoPhaseEngine
open SplitterFast (fastSplitter)
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {z y : SiteData} {i j : SiteEnd S T H} {back : Bool}
  {p q : List (SiteInput S)} {red blue : Option Point}

private theorem same {a b : SiteInput S} (eq : a.p = b.p) :
    (siteRed red a ↔ siteRed red b) ∧ (siteBlue blue a ↔ siteBlue blue b) := by
  obtain ⟨left,right⟩ := a.ray.directions_congr b.ray eq
  simp only [siteRed,rightShadowTest,left,eq,siteBlue,leftShadowTest,right,and_self]

private theorem tests {c : ProtectedColoring z.entries.length}
    {d : ProtectedColoring y.entries.length} {n : ℕ}
    (bits : ExactColors (z:=z) p red blue c) (guard : Joined.Guards back c n)
    (fixed : d.redEnd.val = d.beforeBlue.val)
    (rank : if back then d.redEnd.val = n else d.redEnd.val + n = y.entries.length)
    (len : q.length = y.entries.length)
    (part : if back then q.map SiteInput.p <+: p.map SiteInput.p
      else q.map SiteInput.p <:+ p.map SiteInput.p) :
    Stamp.GuardTests q (if back then red else none) (if back then none else blue) d := by
  have size := bits.1
  have inspect (i) (hi : i < p.length) := bits.2 i hi
  simp only [ProtectedColoring.inspect,Prod.mk.injEq,decide_eq_decide] at inspect
  cases back
  · refine ⟨by simp [siteRed],?_⟩
    intro k hk eq hit
    obtain ⟨left,items⟩ := (show q.map SiteInput.p <:+ p.map SiteInput.p from part)
    have count := congrArg List.length items
    simp only [List.length_append,List.length_map] at count
    have pos : left.length + k < p.length := by omega
    have pt : q[k].p = p[left.length+k].p := by
      have e := congrArg (fun xs => xs[left.length+k]?) items
      simpa [List.getElem?_append_right,List.getElem?_map,hk,pos] using e
    have reach := (inspect _ pos).2.mpr ((same (blue:=blue) (red:=red) pt).2.mp hit)
    change z.entries.length ≤ c.beforeBlue.val + n at guard
    change d.redEnd.val + n = y.entries.length at rank
    omega
  refine ⟨?_,by simp [siteBlue]⟩
  intro k hk eq hit
  obtain ⟨right,items⟩ := (show q.map SiteInput.p <+: p.map SiteInput.p from part)
  have count := congrArg List.length items
  simp only [List.length_append,List.length_map] at count
  have pos : k < p.length := by omega
  have pt : q[k].p = p[k].p := by
    have e := congrArg (fun xs => xs[k]?) items
    have lt : k < (q.map SiteInput.p).length := by simpa using hk
    simpa [List.getElem?_append_left lt,List.getElem?_map,hk,pos] using e
  have reach := (inspect _ pos).1.mpr ((same (blue:=blue) (red:=red) pt).1.mp hit)
  change c.redEnd.val ≤ n at guard
  change d.redEnd.val = n at rank
  omega

theorem Colors.guards (col : Colors z y back)
    (old : z.closed = true → Stamp.Guards τ S T H z)
    (lo : z.lo.matches τ false i) (hi : z.hi.matches τ true j)
    (len : z.keys.length = z.inner.length) (len' : y.keys.length = y.inner.length)
    (pts : p.map SiteInput.p = z.inner.map (Loc.eval τ))
    (ord : p.Pairwise (fun u v => u.p.1 < v.p.1))
    (closed : y.closed = true) (susp : Opening.Retained y) :
    ∃ d, fastSplitter.closed y.handle y.entries d y.splitterPhi y.storage ∧
    ∀ q : List (SiteInput S), q.map SiteInput.p = y.inner.map (Loc.eval τ) →
      Stamp.GuardTests q (if back then i.redExit else none) (if back then none else j.blueExit) d := by
  obtain ⟨cl,cut⟩ := col closed
  rcases cut with rfl|⟨c,n,d,tree,outer,guard,part,post,fixed,rank⟩
  · obtain ⟨d,rep,ok⟩ := old cl susp
    refine ⟨d,rep,?_⟩
    intro q points
    have valid := ok _ _ lo hi q points
    cases back
    · exact ⟨by simp [siteRed],valid.2⟩
    exact ⟨valid.1,by simp [siteBlue]⟩
  obtain ⟨prev,rep,bits⟩ := (old cl).recover len lo hi pts ord
    (by obtain ⟨j,h⟩ := tree; exact ⟨j,c,h⟩)
  refine ⟨d,post,?_⟩
  intro q points
  have size : q.length = y.entries.length := by
    have eq := congrArg List.length points
    simp only [List.length_map] at eq
    simp [SiteData.entries,len',eq]
  apply tests bits (outer.transfer rep guard) fixed rank size
  rw [pts,points]
  cases back
  · exact List.IsSuffix.map _ part
  exact List.IsPrefix.map _ part

end DCH.Unified.Merger.PhysMergerFinal.Start.Trim
