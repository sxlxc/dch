module
public import DCH.Unified.Merger.PhysMergerFinal.Trim.Band
import Mathlib.Tactic

/-! The stationary trim depends only on the two returned cache pointers
and the saved boundary. The proof also covers an empty old splitter. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Trim
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap)
open ColumnRay PerturbCmp Overlay TwoPhaseEngine TwoPhaseEngine.Contact
open scoped Classical

variable {S T V U : Finset Point} {H G : Finset Shortcut} {τ : Params}
  {x y c : ℝ} {east : Bool} {z : SiteData} {b : BoundRec} {v a r : Loc}
  {vs xs ys pre post : List Loc} {s : State} {f : Heap} {q : Exact.Query}
  {i : SiteEnd S V G} {e : EdgeEquality S T H}

def bound (z : SiteData) (east : Bool) := if !east then z.hi else z.lo

def Choice (z : SiteData) (east : Bool) (s : State) (vs : List Loc) :=
  (bankRegs s 7 = .ptr (bound z east).vertex.cache ∧ vs = z.inner) ∨
  (bankRegs s 7 ≠ .ptr (bound z east).vertex.cache ∧ ∃ pre v post,
    z.inner = pre ++ v :: post ∧ bankRegs s 6 = .ptr v.cache ∧ vs = kept (!east) pre post)

theorem choice (res : Contact.Result f east τ xs ys U e s q)
    (chain : xs.map (Loc.eval τ) = UpperChain S) (unique : (xs.map Loc.cache).Nodup)
    (sub : z.inner ⊆ xs) (mv : (bound z east).vertex ∈ xs)
    (m : (bound z east).matches τ (!east) i)
    (old : z.inner.map (Loc.eval τ) = band east S i.point.1 y)
    (lt : axis east i.point.1 < axis east e.point.1) (le : axis east e.point.1 ≤ axis east y) :
    ∃ vs, Choice z east s vs ∧ vs.map (Loc.eval τ) = band east S e.point.1 y ∧
      (between east S i.point.1 e.point.1).card ≤ z.inner.length - vs.length := by
  obtain ⟨ma,mr,edge⟩ := directed_edge res
  obtain ⟨⟨pa,pr,_⟩,_⟩ := res.bank
  have test : bankRegs s 7 = .ptr (bound z east).vertex.cache ↔
      col east τ (directed east q).a < axis east i.point.1 := by
    rw [pr,Word.ptr.injEq]
    exact same_cache chain unique mv mr (old_vertex m) edge lt
  by_cases eq : bankRegs s 7 = .ptr (bound z east).vertex.cache
  · have keep := outside old lt edge (test.mp eq)
    exact ⟨_,.inl ⟨eq,rfl⟩,keep,band_count old keep lt le⟩
  have lo := le_of_not_gt (mt test.mpr eq)
  have hit : (directed east q).a.eval τ ∈ band east S i.point.1 y :=
    mem_band.mpr ⟨edge.1.points.1,lo,edge.2.1.le.trans le⟩
  rw [←old] at hit
  obtain ⟨v,mv,same⟩ := List.mem_map.mp hit
  have nd : (xs.map (Loc.eval τ)).Nodup := by
    rw [chain]
    exact (upperChain_increasing _).imp fun lt eq => lt.ne (congrArg Prod.fst eq)
  have found := List.inj_on_of_nodup_map nd (sub mv) ma same
  subst v
  obtain ⟨pre,post,cut⟩ := List.append_of_mem mv
  have keep := remaining old lt edge cut
  exact ⟨_,.inr ⟨eq,pre,_,post,cut,pa,rfl⟩,keep,band_count old keep lt le⟩

theorem cut_count (res : Contact.Result f east τ xs ys U e s q)
    (chain : xs.map (Loc.eval τ) = UpperChain S) (unique : (xs.map Loc.cache).Nodup)
    (sub : z.inner ⊆ xs) (mv : (bound z east).vertex ∈ xs)
    (m : (bound z east).matches τ (!east) i)
    (old : z.inner.map (Loc.eval τ) = band east S i.point.1 y)
    (lt : axis east i.point.1 < axis east e.point.1) (le : axis east e.point.1 ≤ axis east y) :
    (bankRegs s 7 = .ptr (bound z east).vertex.cache ∧
      z.inner.map (Loc.eval τ) = band east S e.point.1 y ∧
      (between east S i.point.1 e.point.1).card = 0) ∨
    (bankRegs s 7 ≠ .ptr (bound z east).vertex.cache ∧ ∃ pre v post,
      z.inner = pre ++ v :: post ∧ bankRegs s 6 = .ptr v.cache ∧
      (kept (!east) pre post).map (Loc.eval τ) = band east S e.point.1 y ∧
      (between east S i.point.1 e.point.1).card ≤
        if east then pre.length + 1 else post.length + 1) := by
  obtain ⟨vs,choose,pts,count⟩ := choice res chain unique sub mv m old lt le
  rcases choose with ⟨eq,rfl⟩|⟨ne,pre,v,post,cut,near,rfl⟩
  · exact .inl ⟨eq,pts,by omega⟩
  refine .inr ⟨ne,pre,v,post,cut,near,pts,?_⟩
  cases east <;> simp [kept,cut] at count ⊢ <;> omega

end DCH.Unified.Merger.PhysMergerFinal.Start.Trim
