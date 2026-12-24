module
public import DCH.Unified.Merger.SpineFront.GuardRun
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open CutList Extract
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : ArchivePath.State}
  {x : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  (post : PostSlab root I J K G u b flip p xs h f s owned ext x a lo hi rows l r)

variable {y : Data} {vs us : List Loc} {d : Bool} {c z : Cut} {v w : Loc}
  (out : Forecast x y I J K G b flip a lo hi xs vs)

def PinnedRow (g : Heap) (c : Cut) (l r : Loc) :=
  Definitions g c ∧ ∃ q, g.lookup c.addr = some q ∧ q 0 = .ptr c.left.cache ∧
    q 1 = .ptr c.right.cache ∧ q 8 = .ptr l.cache ∧ q 9 = .ptr r.cache

def GuardRows (y : Data) (g : Heap) :=
  ∀ d, ∀ c ∈ y.cuts d, ∃ l r, Bracket (y.lane d) c l r ∧ PinnedRow g c l r

/-- A forecast must supply a bracket at the cache addresses written by
the local pin update. A shared guard can disappear when two clipped runs
become consecutive. -/
def GuardUpdate (I J : Inputs) (K G : Finset Point) (b flip : Bool) (xs : List Point) :=
  ∀ x y a lo hi vs (g : Heap), Forecast x y I J K G b flip a lo hi xs vs →
    CutEndpoints x g →
    (∀ d, ∀ c ∈ x.cuts d, Definitions g c ∧
      ∃ row, g.lookup c.addr = some row ∧ row 0 = .ptr c.left.cache ∧
        row 1 = .ptr c.right.cache) →
    GuardRows y (repaired g lo a.pivot hi vs)

include post out
theorem Forecast.guard_rows (edit : PerturbedEdit I K b p xs J G flip)
    (mc : c ∈ y.cuts d)
    (tips : (c.left.point ∈ (y.lane d).map Loc.point → c.left.point ∈ (x.lane d).map Loc.point) ∧
      (c.right.point ∈ (y.lane d).map Loc.point → c.right.point ∈ (x.lane d).map Loc.point))
    (guarded : ∀ z ∈ x.cuts d, ∀ v w, Bracket (x.lane d) z v w →
      v.point ∈ (y.lane d).map Loc.point →
      (fallback a.pivot (westGuard lo hi vs) v).point = v.point)
    (guarded' : ∀ z ∈ x.cuts d, ∀ v w, Bracket (x.lane d) z v w →
      w.point ∈ (y.lane d).map Loc.point →
      (fallback a.pivot (eastGuard lo hi vs) w).point = w.point)
    (covers : ∀ z ∈ x.cuts d, ∀ v w, Bracket (x.lane d) z v w →
      ∀ᶠ τ in levels, Covers τ (y.lane d) c
        (fallback a.pivot (westGuard lo hi vs) v) (fallback a.pivot (eastGuard lo hi vs) w)) :
    ∃ l r, Bracket (y.lane d) c l r ∧
      PinnedRow (retarget ext lo a.pivot hi (westGuard lo hi vs).cache (eastGuard lo hi vs).cache) c l r := by
  obtain ⟨z,mz,addr,left,right⟩ := out.cuts d c mc
  have old := (retained_mem.mp mz).1
  obtain ⟨defs,v,w,br,q,lk,one,two,west,east⟩ :=
    post.repointed old (westGuard lo hi vs) (eastGuard lo hi vs)
  have interval := covers z old v w br
  obtain ⟨_,ml,mr,cl,cr,_⟩ := interval.exists
  refine ⟨_,_,⟨ml,mr,cl,cr,?_,?_,out.hit edit.pivot.2.2.2 mc,
    interval.mono fun _ h => h.2.2.2.2⟩,?_,_,?_,?_,?_,west,east⟩
  · intro hit
    have eq := br.leftTip ((congrArg Loc.point left) ▸ tips.1 hit)
    exact (guarded z old v w br (eq.symm ▸ ((congrArg Loc.point left) ▸ hit))).trans
      (eq.trans (congrArg Loc.point left).symm)
  · intro hit
    have eq := br.rightTip ((congrArg Loc.point right) ▸ tips.2 hit)
    exact (guarded' z old v w br (eq.symm ▸ ((congrArg Loc.point right) ▸ hit))).trans
      (eq.trans (congrArg Loc.point right).symm)
  · unfold Definitions;rw [left,right];exact defs
  · rw [addr];exact lk
  · rw [left];exact one
  rw [right];exact two

omit post out in
theorem Forecast.guards
    (rows : GuardRows y (repaired ext lo a.pivot hi vs))
    {g : Heap} (caches : ∀ d, ∀ v ∈ y.lane d, LiveCache g v)
    (retain : ∀ d, ∀ c ∈ y.cuts d, ∀ v w, PinnedRow
      (retarget ext lo a.pivot hi (westGuard lo hi vs).cache (eastGuard lo hi vs).cache) c v w →
      PinnedRow g c v w) :
    SurvivingCutPins y g := by
  intro d c mc
  obtain ⟨l,r,br,row⟩ := rows d c mc
  obtain ⟨defn,head⟩ := retain d c mc l r row
  obtain ⟨_,lv,cv⟩ := caches _ _ br.left
  obtain ⟨_,lw,cw⟩ := caches _ _ br.right
  exact ⟨defn,l,r,br,⟨_,_,lv,lw,cv,cw⟩,head⟩

end DCH.Unified.Merger.SpineFront
