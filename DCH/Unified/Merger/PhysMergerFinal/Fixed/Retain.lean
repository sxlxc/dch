module
public import DCH.Unified.Merger.PhysMergerFinal.Fixed.Touch
public import DCH.Unified.Merger.PhysMergerFinal.Launch.Inner
public import DCH.Unified.Merger.PhysMergerFinal.CrossingLost
public import DCH.Unified.Merger.DisjointCoreWindow.ExteriorOrientation
import Mathlib.Tactic

/-! A ray remaining on an obsolete line must be found by the replacement scan. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out} {z : SiteData}
  {east : Bool} {value low high : Word}

variable {y : SiteData}

namespace Fixed
open Launch (oldInner oldOuter edited family)
open DisjointCoreCreate.Anchors
open CutList

variable {line : Line} {a d : Loc} {τ : Params}

def InSlice (w : Work root I J K G u b flip p xs h f s out) (τ : Params) (v : Point) :=
  v.1 ∈ Set.Ioo (w.lo.eval τ).1 (w.hi.eval τ).1 ∧
    v.2 = roof (UpperChain (edited w τ)) v.1

theorem touch_current (edit : PerturbedEdit I K b p xs J G flip)
    (old : ColumnRay.Oriented w.x b a d) (first : a ∈ line.hitA) (last : d ∈ line.hitB) :
    ∀ᶠ τ in levels, ∀ v ∈ upperClosure (edited w τ), v ∉ edited w τ → line.exitAt τ v →
      ColumnRay.Oriented w.data b a d ∨ InSlice w τ v := by
  obtain ⟨_,_,pre⟩ := w.post.slab
  filter_upwards [w.ordered,w.pivot_key edit,TieBookWrapper.padded pre.logical.legal K,
    w.post.expiry] with τ ord key pad expiry
  obtain ⟨ctx,_⟩ := ord
  have dir : Direction τ (painted τ I K) w.x b := ctx.cert.directions b
  intro v live off hit
  rcases old with ⟨_,edge⟩|⟨k,mk,rfl,rfl⟩
  · obtain ⟨l,r,path,now⟩ := w.post.model.span
    by_cases bad : a = w.a.pivot ∨ d = w.a.pivot
    · have adj := DisjointCoreCreate.Bridge.Consecutive.eval (p:=a) (q:=d) edge
        (dir.source.trans (pad.legal.side_canonical b))
      have pivot := (key w.a.pivot (by simp [path])).mp rfl
      right
      apply raw_touch ctx.fr.edit ctx.fr.left ctx.fr.right ctx.fr.shrink adj _
        (meet_on hit first last adj.2.2.1) live off
      rw [ctx.old,←pivot]
      exact bad.imp (congrArg _) (congrArg _)
    left
    rw [not_or] at bad
    refine .inl ⟨rfl,?_⟩
    rw [now]
    exact away_pair (l ++ [w.lo]) (w.hi::r) _ bad.1 bad.2
      (by simpa only [path,List.append_assoc,List.cons_append,List.nil_append] using edge)
  by_cases gone : k ∈ SpineFront.obsolete w.x b w.a w.lo w.hi flip xs
  · rw [expiry] at gone
    obtain ⟨_,cut,ev,inactive⟩ := Finset.mem_filter.mp gone
    have member : cut ∈ family w τ := List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨k,mk,ev⟩)
    have lt := dir.valid k mk
    obtain rfl := Option.some.inj (ev.symm.trans
      (SymbolicCreate.SymShortcut.evalOption_eq_some (s:=k.symbolic) (t:=τ) (sc:=⟨_,_,lt⟩) rfl rfl))
    exact .inr (expired_touch ctx.fr.edit ctx.fr.left ctx.fr.right ctx.fr.shrink
      (dir.active _ member).1 inactive (meet_on hit first last lt) live off)
  have retained : k ∈ retainedCuts w.x b (SpineFront.obsolete w.x b w.a w.lo w.hi flip xs) b := by
    simp [retainedCuts,mk,gone]
  have mem : (k.addr,k.left,k.right) ∈
      (w.data.cuts b).map (fun c => (c.addr,c.left,c.right)) := by
    rw [w.post.model.retained]
    exact List.mem_map_of_mem retained
  obtain ⟨u,mu,eq⟩ := List.mem_map.mp mem
  simp only [Prod.mk.injEq] at eq
  exact .inl (.inr ⟨u,mu,eq.2⟩)

theorem rejected (w : Work root I J K G u b flip p xs h f s out)
    (no : ∀ a d, pair (w.lo :: (w.vs ++ [w.hi])) a d → Safe w.data b line east a d ≠ true) :
    ∀ᶠ τ in levels, ∀ q : PointCertificate (oldInner w τ) (edited w τ) (family w τ),
      Adjacent (upperVertices (oldInner w τ)) (line.a.eval τ) (line.b.eval τ) →
      (endpoint east line.a line.b).eval τ = q.origin →
      facing q east ∉ edited w τ ∧ ¬ InSlice w τ (facing q east) := by
  have pin := front_pinned w.post (fun _ _ rd => rd) b
  obtain ⟨cut,_⟩ := w.slice (fun _ _ rd => rd)
  filter_upwards [w.ordered,w.post.model.exact,precise line w.data b] with τ ready geo sg
  intro q edge org
  obtain ⟨input,_⟩ := ready
  obtain ⟨g,_,own⟩ := geo b
  have chain : ChainAt (w.data.lane b) τ (edited w τ) := input.chains b
  refine ⟨fun hit => avoids input.fr.gp input.fr.dis edge hit (on_ray edge org).1,?_⟩
  rintro ⟨mid,height⟩
  obtain ⟨a,d,seq,raw,span,meet⟩ := slice chain cut mid height
  have ma : a ∈ w.data.lane b := by
    obtain ⟨i,j,e⟩ := cut
    have hx := (w.slice_edge chain seq).1
    simp at hx; simp [e];tauto
  have md : d ∈ w.data.lane b := by
    obtain ⟨i,j,e⟩ := cut
    have hx := (w.slice_edge chain seq).2.1
    simp at hx; simp [e];tauto
  have sw := ray_switch input.fr.gp input.fr.dis edge org raw span meet
  exact no a d seq ((selected_iff pin own g.valid g.region sg ma md edge org raw).mpr ⟨sw,meet⟩)

end Fixed
end DCH.Unified.Merger.PhysMergerFinal.Start
