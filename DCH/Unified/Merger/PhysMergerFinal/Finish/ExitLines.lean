module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.TagInvariant
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Wall
import Mathlib.Tactic

/-! Every exit facing into the interior of the other lane is supported by
either an edge of that lane or the two original definitions of a cut. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Start
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out} {z : SiteData}
  {east : Bool} {value : Word}


variable {x : Data} {e : Bool} {τ : Params} {S T : Finset Point} {H : Finset Shortcut}

def tips (x : Data) (e : Bool) :=
  (x.lane e).map Loc.point ++ (x.cuts e).flatMap (fun k => [k.left.point,k.right.point])

theorem tips_side (logic : Logical x I K u) (tags : TaggedCuts x)
    (q : TaggedPoint) (mq : q ∈ tips x e) : Columns.side q = e := by
  rcases List.mem_append.mp mq with lane|earlier
  · rw [logic.sources] at lane
    exact source_side lane
  obtain ⟨c,m,h⟩ := List.mem_flatMap.mp earlier
  rcases List.mem_cons.mp h with rfl|last
  · exact (tags _ _ m).1
  obtain rfl := List.mem_singleton.mp last
  exact (tags _ _ m).2

theorem tips_separate (logic : Logical x I K u) (tags : TaggedCuts x) (e : Bool)
    (p : TaggedPoint) :
    ∀ᶠ τ in levels, ∀ a ∈ tips x (!e), ∀ b ∈ tips x (!e),
      ∀ c ∈ tips x e, ∀ d ∈ tips x e,
        (a.eval τ).1 < (b.eval τ).1 → (c.eval τ).1 < (d.eval τ).1 →
        edgeHeight (a.eval τ) (b.eval τ) (p.eval τ).1 ≠
          edgeHeight (c.eval τ) (d.eval τ) (p.eval τ).1 := by
  refine (eventually_all_finite (tips x (!e)).finite_toSet).mpr fun a ha =>
    (eventually_all_finite (tips x (!e)).finite_toSet).mpr fun b hb =>
      (eventually_all_finite (tips x e).finite_toSet).mpr fun c hc =>
        (eventually_all_finite (tips x e).finite_toSet).mpr fun d hd => ?_
  exact Columns.separate a b c d p (tips_side logic tags a ha) (tips_side logic tags b hb)
    (by rw [Bool.not_not];exact tips_side logic tags c hc)
    (by rw [Bool.not_not];exact tips_side logic tags d hd)

theorem tip_of_vertex (chain : (x.lane e).map (Loc.eval τ) = UpperChain S)
    (mem : p ∈ upperVertices S) : ∃ q ∈ tips x e, q.eval τ = p := by
  have hit := mem_upperChain.mpr mem
  rw [←chain] at hit
  obtain ⟨a,m,rfl⟩ := List.mem_map.mp hit
  exact ⟨a.point,List.mem_append_left _ (List.mem_map_of_mem m),rfl⟩

theorem tip_support (chain : (x.lane e).map (Loc.eval τ) = UpperChain T)
    (inner : InnerSpan (UpperChain T) p.1)
    (point : p ∈ frontier (clippedRegion (upperClosure T) (x.family τ e))) :
    ∃ a ∈ tips x e, ∃ b ∈ tips x e, (a.eval τ).1 < (b.eval τ).1 ∧
      p.2 = edgeHeight (a.eval τ) (b.eval τ) p.1 := by
  have ord := upperChain_increasing T
  rw [←chain,List.pairwise_map] at ord
  have spans : Exact.Spans (x.lane e) τ p := by
    rw [←chain] at inner
    obtain ⟨⟨_,l,lo⟩,_,r,hi⟩ := inner
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp l
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp r
    exact ⟨⟨a,ma,lo.le⟩,b,mb,hi⟩
  obtain ⟨v,eq,_,lo,hi⟩ := Exact.bracket_exists ord spans
  have pair : x.lane e = v.before ++ v.l :: v.r :: v.after_ := by
    simp [←eq,ColumnRay.Window.all,ColumnRay.Window.left,ColumnRay.Window.right]
  have edge : Adjacent (upperVertices T) (v.l.eval τ) (v.r.eval τ) :=
    DisjointCoreCreate.Bridge.Consecutive.eval ⟨_,_,pair⟩ chain
  rcases frontier_on_original_or_cut edge ⟨lo,hi.le⟩ point
      (SpliceView.clipped_interior_column inner) with line|⟨cut,mem,line⟩
  · obtain ⟨a,ma,eq⟩ := tip_of_vertex chain edge.1
    obtain ⟨b,mb,eq'⟩ := tip_of_vertex chain edge.2.1
    exact ⟨a,ma,b,mb,by rw [eq,eq']; exact edge.2.2.1,by rw [eq,eq']; exact line⟩
  obtain ⟨k,mk,ev⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp mem)
  have sub : [k.left.point,k.right.point] ⊆ tips x e :=
    fun _ m => List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,mk,m⟩)
  change k.symbolic.evalOption τ = some cut at ev
  unfold SymbolicCreate.SymShortcut.evalOption at ev
  split at ev
  · cases Option.some.inj ev
    exact ⟨k.left.point,sub (by simp),k.right.point,sub (by simp),by assumption,line⟩
  contradiction

theorem interval {i j : SiteEnd S T H} (ord : i.Ordered j) (back : Bool) :
    (if back then j.toLeft else i.toRight).1 ∈ Set.Icc i.point.1 j.point.1 := by
  have le : i.point.1 ≤ i.toRight.1 := by
    cases i with
    | equality => exact le_rfl
    | selected c => exact c.origin_mem.2
  have ge : j.toLeft.1 ≤ j.point.1 := by
    cases j with
    | equality => exact le_rfl
    | selected c => exact c.origin_mem.1
  have mid := i.exits_ordered j ord
  cases back
  · exact ⟨le,mid.trans ge⟩
  exact ⟨le.trans mid,ge⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish
