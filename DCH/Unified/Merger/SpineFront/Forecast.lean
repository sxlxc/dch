module
public import DCH.Unified.Merger.SpineFront.LaneModel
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

/-- The predicted lane and cut families do not depend on the perturbation
level. The store specifies the sites to omit from the incidence lists. -/
structure Forecast (x y : Data) (I J : Inputs) (K G : Finset Point) (b flip : Bool)
    (a : Anchors) (lo hi : Loc) (xs : List Point) (fresh : List Loc) : Prop where
  span : ∃ pre tail, x.lane b = pre ++ lo :: a.pivot :: hi :: tail ∧
    y.lane b = (pre ++ [lo]) ++ fresh ++ hi :: tail
  other : y.lane (!b) = x.lane (!b)
  src : ∀ d, (y.lane d).map Loc.point = source J G d
  cuts : ∀ d, ∀ c ∈ y.cuts d, ∃ z ∈ retainedCuts x b (obsolete x b a lo hi flip xs) d,
    c.addr = z.addr ∧ c.left = z.left ∧ c.right = z.right
  retained : ∀ d, (y.cuts d).map (fun c => (c.addr,c.left,c.right)) =
    (retainedCuts x b (obsolete x b a lo hi flip xs) d).map (fun c => (c.addr,c.left,c.right))
  exact : ∀ᶠ τ in levels, ∀ d, CutList.Geometry τ (painted τ I K) (painted τ J G) x y d ∧
    (y.lane d).map (Loc.eval τ) = (painted τ J G).side d ∧ CurrentOwners τ y d

include post
theorem PostSlab.forecast (edit : PerturbedEdit I K b p xs J G flip)
    {vs : List Loc} (pts : vs.map Loc.point = packet flip b xs) (z : Store R_win 10) :
    ∃ data, Forecast x data I J K G b flip a lo hi xs (vs.map (assigned x lo a.pivot hi)) ∧
      ∀ d, data.cuts d = (retainedCuts x b (obsolete x b a lo hi flip xs) d).map (scrubCut z) := by
  obtain ⟨_,other,⟨pre,tail,span,cur⟩,_⟩ := post.plan edit
  let gone := obsolete x b a lo hi flip xs
  let lane := (pre ++ [lo]) ++ vs.map (assigned x lo a.pivot hi) ++ hi :: tail
  let data := exteriorData x z b lane gone
  have old : x.lane b = (pre ++ [lo]) ++ a.pivot :: hi :: tail := by simp [span]
  have now := post.assigned_source edit old pts gone z
  refine ⟨data,⟨⟨pre,tail,span,by simp [data,exteriorData,lane]⟩,
    by simp [data,exteriorData],?_,?_,?_,?_⟩,fun _ => rfl⟩
  · intro d
    by_cases e : d = b
    · subst d
      simpa only [data,exteriorData,lane,ite_true] using
        cur _ (assigned_points.trans pts : (vs.map (assigned x lo a.pivot hi)).map _ = _)
    have ne : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
    simpa [data,exteriorData,ne] using other
  · intro d c m
    obtain ⟨w,mw,rfl⟩ := List.mem_map.mp m
    exact ⟨_,mw,rfl,rfl,rfl⟩
  · intro d
    simp [data,exteriorData,gone,List.map_map,Function.comp_def,scrubCut]
  filter_upwards [(post.decision edit).2,post.logical.cert,edit.geometry,now] with τ eq cert step own
  exact fun d => ⟨CutList.geometry step.1 (cert.directions d) eq z lane,own d⟩

omit post in
theorem Forecast.hit {y : Data} {fresh : List Loc} (out : Forecast x y I J K G b flip a lo hi xs fresh)
    (ok : J.Legal) {d : Bool} {c : Cut} (mc : c ∈ y.cuts d) :
    ∃ v ∈ y.lane d, v.shortcut = some c.addr := by
  obtain ⟨τ,spec,pad⟩ := (out.exact.and (TieBookWrapper.padded ok G)).exists
  obtain ⟨geo,src,own⟩ := spec d
  have lt := geo.valid _ mc
  let k : Shortcut := ⟨_,_,lt⟩
  have ev : c.symbolic.evalOption τ = some k := by
    rw [SymbolicCreate.SymShortcut.evalOption,dite_eq_left (show (c.symbolic.left.eval τ).1 <
      (c.symbolic.right.eval τ).1 from lt)];rfl
  obtain ⟨q,mq,high⟩ := (geo.active k (List.mem_toFinset.mpr (List.mem_filterMap.mpr
    ⟨_,mc,ev⟩))).1
  rw [← mem_upperChain,←pad.legal.side_canonical,←src] at mq
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp mq
  exact ⟨v,mv,(own _ mv c mc).mpr ⟨_,ev,high⟩⟩

end DCH.Unified.Merger.SpineFront
