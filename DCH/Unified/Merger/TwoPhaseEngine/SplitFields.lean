module
public import DCH.Unified.Merger.TwoPhaseEngine.SplitRegion
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open TieBookWrapper (Heap)
open PerturbCmp ColumnRay
open scoped Classical

variable {f g h : Heap} {z y b : SiteData} {l r : ColumnRay.Shot} {i : ℕ}
  {S T : Finset Point} {H : Finset Shortcut} {c : PointCertificate S T H}
  {x : Data} {sd : Bool} {τ : Params} {xs : List ℕ}

theorem Allocation.fields (alloc : Allocation g h z i l r) (plain : z.owner = none)
    (west : Written f l true y) (east : Written f r false b) :
    y.lo = z.lo ∧ b.hi = z.hi ∧
    (freshRows l r ++ descriptors z).Perm (b.ids ++ y.ids) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl⟩ := alloc
  obtain ⟨⟨_,_,_,rfl⟩,_⟩ := west
  obtain ⟨⟨_,_,_,rfl⟩,_⟩ := east
  refine ⟨rfl,rfl,List.perm_iff_count.mpr ?_⟩
  intro k
  simp only [freshRows,Shot.cells,childShot,Shot.bound,boundary,Divide.child,Divide.pending,
    Divide.edge,takeSite,dropSite,ite_true,Bool.false_eq_true,ite_false,site_parts,descriptors,
    Scan.finished,Scan.installHit,Scan.record,plain,Option.map_none,Option.map_some,Option.toList_some,
    Option.toList_none,List.count_append,List.count_cons,List.count_nil]
  omega

theorem Written.headers (west : Written f l true y) (east : Written f r false b) :
    y.addr = l.site.addr ∧ b.addr = r.site.addr ∧
    y.hi.addr = (l.bound true).addr ∧ b.lo.addr = (r.bound false).addr ∧
    f.lookup y.hi.addr = some (boundRow y.hi l.stop) ∧
    f.lookup b.lo.addr = some (boundRow b.lo r.stop) := by
  obtain ⟨⟨_,_,_,rfl⟩,_,left⟩ := west
  obtain ⟨⟨_,_,_,rfl⟩,_,right⟩ := east
  exact ⟨rfl,rfl,rfl,rfl,left,right⟩

theorem Landed.region (shots : Landed x sd τ c h l r f)
    (live : Region h g (freshRows l r ++ xs)) :
    Region f g (freshRows l r ++ xs) ∧ ∀ i ∈ xs, f.lookup i = h.lookup i := by
  obtain ⟨⟨_,one,two⟩,mem,_⟩ := shots
  have keep (i) (m : i ∉ freshRows l r) : f.lookup i = h.lookup i := by
    simp only [freshRows,List.mem_append,not_or] at m
    exact (two.read m.1.1.2).trans (one.read m.1.1.1)
  refine ⟨live.update (by ext;rw [Finmap.mem_keys,Finmap.mem_keys,mem]) ?_,?_⟩
  · exact fun i m => keep i (fun k => live.free i (List.mem_append_left _ k) m)
  exact fun i m => keep i (fun k => (List.nodup_append.mp live.unique).2.2 _ k _ m rfl)

end DCH.Unified.Merger.TwoPhaseEngine.Refine
