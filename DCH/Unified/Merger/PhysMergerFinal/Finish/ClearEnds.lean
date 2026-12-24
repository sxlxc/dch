module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Separators
public import DCH.Unified.Merger.TwoPhaseEngine.FrontPaths
import Mathlib.Tactic

/-! The open interval of a bracket is one clipped run. A guard claimed
by another cut would leave no place for the separating vertex. -/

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


open Set CutList
variable {x y : Data} {d : Bool} {T : Finset Point} {H : Finset Shortcut}
  {k j : Shortcut} {τ : Params} {c : Cut} {l r : Loc}

theorem separated_guard {U : List Point} (sep : Separated T H)
    (lane : (y.lane d).map (Loc.eval τ) = U) (eq : T = List.toFinset U)
    (owners : CurrentOwners τ y d)
    (family : y.family τ d ⊆ H)
    (targets : ∀ v ∈ y.lane d, ∀ i ∈ v.shortcut, ∃ k ∈ y.cuts d, k.addr = i)
    (mc : c ∈ y.cuts d) (br : DisjointCore.Bracket (y.lane d) c l r)
    (run : ∀ v ∈ y.lane d, v.shortcut = some c.addr ↔
      (v.eval τ).1 ∈ Ioo (l.eval τ).1 (r.eval τ).1) :
    l.shortcut = none ∧ r.shortcut = none := by
  subst T
  subst U
  have inside (v : Loc) (m : v ∈ y.lane d) :
      v.eval τ ∈ ((y.lane d).map (Loc.eval τ)).toFinset :=
    List.mem_toFinset.mpr (List.mem_map_of_mem m)
  obtain ⟨v,mv,clip⟩ := br.nonempty
  obtain ⟨k,ev,hv⟩ := (owners v mv c mc).mp clip
  obtain ⟨lo,hi⟩ := (run v mv).mp clip
  have mk := family (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,mc,ev⟩))
  have other (a : Loc) (m : a ∈ y.lane d) (bad : a.shortcut ≠ some c.addr)
      (hit : a.shortcut ≠ none) :
      ∃ j ∈ H, k ≠ j ∧ j.height (a.eval τ).1 < (a.eval τ).2 := by
    obtain ⟨i,mi⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr hit)
    obtain ⟨cut,mcut,rfl⟩ := targets a m i mi
    obtain ⟨j,ej,hj⟩ := (owners a m _ mcut).mp mi
    refine ⟨j,family (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,mcut,ej⟩)),?_,hj⟩
    rintro rfl
    exact bad ((owners a m c mc).mpr ⟨_,ev,hj⟩)
  have full (q : Point) (m : q ∈ ((y.lane d).map (Loc.eval τ)).toFinset)
      (bounds : q.1 ∈ Ioo (l.eval τ).1 (r.eval τ).1) (below : q.2 ≤ k.height q.1) : False := by
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
    obtain ⟨t,et,ht⟩ := (owners a ma _ mc).mp ((run a ma).mpr bounds)
    obtain rfl := Option.some.inj (ev.symm.trans et)
    exact ht.not_ge below
  constructor
  · by_contra hit
    obtain ⟨j,mj,ne,hj⟩ := other _ br.left br.neLeft hit
    obtain ⟨q,mq,⟨lq,qv⟩,_,low⟩ := sep j mj k mk ne.symm
      _ (inside _ br.left) _ (inside _ mv) lo hj hv
    exact full q mq ⟨lq,qv.trans hi⟩ low
  by_contra hit
  obtain ⟨j,mj,ne,hj⟩ := other _ br.right br.neRight hit
  obtain ⟨q,mq,⟨vq,qr⟩,low,_⟩ := sep k mk j mj ne
    _ (inside _ mv) _ (inside _ br.right) hi hv hj
  exact full q mq ⟨lo.trans vq,qr⟩ low

theorem clear_ends (spaced : SpacedCuts w.x d I K) : ClearEnds w.data d := by
  intro c mc l r br
  obtain ⟨τ,old,exact_,cert,_,run⟩ := (spaced.and
    (w.post.model.exact.and ((before w).logical.cert.and br.run))).exists
  obtain ⟨geo,src,own⟩ := exact_ d
  apply separated_guard (old.after geo.shrink ?_) src rfl own
    (fun _ m => ((geo.exactFamily _).mp m).1) (w.post.targets _) mc br run
  refine ⟨w.a.pivot.eval τ,?_⟩
  intro a ma ne
  rw [←(cert.directions d).source] at ma
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ma)
  rw [←src,List.mem_toFinset]
  apply List.mem_map_of_mem
  by_cases same : d = b
  · subst d
    obtain ⟨_,_,prev,now⟩ := w.post.model.span
    have diff : v ≠ w.a.pivot := fun eq => ne (by rw [eq])
    simp [prev,diff] at mv
    simp [now]
    tauto
  have e : d = !b := by cases b <;> cases d <;> first | rfl | contradiction
  subst d
  rwa [w.post.model.other]

theorem clear_of_chords (chords : Chords w.x d) : ClearEnds w.data d :=
  clear_ends (w:=w) (SpacedCuts.of_chords (before w) chords)

end DCH.Unified.Merger.PhysMergerFinal.Finish
