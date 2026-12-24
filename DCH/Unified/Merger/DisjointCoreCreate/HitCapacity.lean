module
public import DCH.Unified.Merger.DisjointCoreCreate.IncidentCert
public import DCH.Unified.Merger.DisjointCore.HitIndex
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open Set Overlay
namespace Capacity
variable {S T : Finset Point} {G : Finset Shortcut}
local notation "Cert" => PointCertificate S T G

def rays (Q : Finset Cert) (hi : Bool) (m k : ℝ) :=
  Q.filter fun c => let p := if hi then c.left else c.right
                    p.2 = m*p.1 + k

/-- Clipping can shorten a supporting edge. Use the extreme contacts in the
finite ray set to construct an edge of the clipped region. If all contacts
share one column, disjoint intervals allow at most one origin there. -/
theorem on_support_disjoint (Q : Finset Cert)
    (maxi : (Q : Set Cert).PairwiseDisjoint PointCertificate.interval)
    (m k : ℝ) (support : ∀ p ∈ clippedRegion (upperClosure T) G, p.2 ≤ m*p.1+k) :
    (rays Q true m k).card + (rays Q false m k).card ≤ 4 := by
  let B := clippedRegion (upperClosure T) G
  let P := ((Q.image PointCertificate.left) ∪ (Q.image PointCertificate.right)).filter
    fun p => p.2 = m*p.1+k
  have points (hi : Bool) (c : Cert) (mem : c ∈ rays Q hi m k) :
      (if hi then c.left else c.right) ∈ P := by
    obtain ⟨n,e⟩ := Finset.mem_filter.mp mem
    refine Finset.mem_filter.mpr ⟨Finset.mem_union.mpr ?_,e⟩
    cases hi
    · exact .inr (Finset.mem_image_of_mem _ n)
    exact .inl (Finset.mem_image_of_mem _ n)
  have contact (p : Point) (mem : p ∈ P) : p ∈ B ∧ p.2 = m*p.1+k := by
    have closed : IsClosed B := (isClosed_upperClosure T).inter
      (isClosed_iInter fun h => isClosed_iInter fun _ => h.halfplane_closed)
    obtain ⟨n,e⟩ := Finset.mem_filter.mp mem
    refine ⟨?_,e⟩
    rw [← closed.closure_eq]
    rcases Finset.mem_union.mp n with l|r
    · obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp l
      exact c.leftExit.1
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp r
    exact c.rightExit.1
  by_cases spread : ∃ a ∈ P, ∃ b ∈ P, a.1 < b.1
  · obtain ⟨a,ha,b,hb,lt⟩ := spread
    obtain ⟨u,hu,low⟩ := Finset.exists_min_image P Prod.fst ⟨a,ha⟩
    obtain ⟨v,hv,high⟩ := Finset.exists_max_image P Prod.fst ⟨b,hb⟩
    let e : SupportedEdge B := ⟨u,v,m,k,(low a ha).trans_lt (lt.trans_le (high b hb)),
      (contact _ hu).1,(contact _ hv).1,(contact _ hu).2,(contact _ hv).2,support⟩
    have seg (p : Point) (n : p ∈ P) : p ∈ segment ℝ e.a e.b := by
      have he : (p.1,e.slope*p.1+e.intercept) = p := Prod.ext rfl (contact _ n).2.symm
      exact he ▸ (e.graph_mem (convex_clippedRegion (convex_upperClosure T) G)
        (x:=p.1) ⟨low p n,high p n⟩).1
    refine le_trans (Nat.add_le_add (Finset.card_le_card ?_) (Finset.card_le_card ?_))
      (atMostFourRayHits e Q maxi)
    · exact fun c n => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp n).1,seg _ (points true c n)⟩
    exact fun c n => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp n).1,seg _ (points false c n)⟩
  have one (hi : Bool) : (rays Q hi m k).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro c hc d hd
    by_contra ne
    have eq (p q : Point) (i : p ∈ P) (j : q ∈ P) : p.1 = q.1 :=
      le_antisymm (le_of_not_gt fun h => spread ⟨q,j,p,i,h⟩)
        (le_of_not_gt fun h => spread ⟨p,i,q,j,h⟩)
    have x := eq _ _ (points hi c hc) (points hi d hd)
    have mem (a : Cert) : (if hi then a.left else a.right).1 ∈ a.interval := by
      have l := a.origin_mem.1.trans a.origin_mem.2
      cases hi
      · exact ⟨l,le_rfl⟩
      exact ⟨le_rfl,l⟩
    exact Set.disjoint_left.mp (maxi (Finset.mem_filter.mp hc).1
      (Finset.mem_filter.mp hd).1 ne) (mem c) (x.symm ▸ mem d)
  exact (Nat.add_le_add (one true) (one false)).trans (by decide)

theorem on_support (Q : Finset Cert) (maxi : PointCertificate.Maximal Q)
    (m k : ℝ) (support : ∀ p ∈ clippedRegion (upperClosure T) G, p.2 ≤ m*p.1+k) :
    (rays Q true m k).card + (rays Q false m k).card ≤ 4 :=
  on_support_disjoint Q maxi.1 m k support

end Capacity

end DCH.Unified.Merger.DisjointCoreCreate
