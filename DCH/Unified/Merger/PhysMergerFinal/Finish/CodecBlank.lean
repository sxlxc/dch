module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecDepth
import Mathlib.Tactic

/-! A deep edit preserves the entire clipped region on either side. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList
variable {b flip : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params}

open Set Overlay SpliceView ApplyShortcuts CreateShortcuts

theorem fixed_region {A B : Inputs} {view : SpliceView}
    (tst : TestCase x b a lo hi τ A (B.side b).toFinset view)
    (shrinks : upperClosure (B.side b).toFinset ⊆ upperClosure (A.side b).toFinset)
    (buried : Buried lo a.pivot hi)
    (graph : Graph x root h) :
    clippedRegion (upperClosure (B.side b).toFinset) (x.family τ b) =
      clippedRegion (upperClosure (A.side b).toFinset) (x.family τ b) := by
  have mp := tst.lane (by simp : a.pivot ∈ [lo,a.pivot,hi])
  obtain ⟨i,key⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr buried.marked)
  have old := graph.shortcut _ (inAll mp) i key
  rw [lane_side graph mp] at old
  obtain ⟨c,mc,rfl⟩ := List.mem_map.mp old
  obtain ⟨k,ev,lower⟩ := (tst.direction.owners lo (tst.lane (by simp)) c mc).mp
    (buried.left.trans key)
  obtain ⟨w,test,upper⟩ := (tst.direction.owners hi (tst.lane (by simp)) c mc).mp
    (buried.right.trans key)
  obtain rfl := Option.some.inj (ev.symm.trans test)
  have mk : k ∈ x.family τ b := List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,mc,ev⟩)
  ext p
  rw [mem_clippedRegion,mem_clippedRegion]
  refine ⟨fun hp => ⟨shrinks hp.1,hp.2⟩,fun hp => ⟨?_,hp.2⟩⟩
  by_cases col : p.1 ∈ Icc (lo.eval τ).1 (hi.eval τ).1
  · have le := hp.2 _ mk
    have lt := (tst.valid.old_left_link tst.left).2.2.1.trans
      (tst.valid.old_right_link tst.right).2.2.1
    have chord := (convex_upperClosure (B.side b).toFinset).segment_subset
      (tst.valid.anchor_present (.inl tst.left)).2.1
      (tst.valid.anchor_present (.inr tst.right)).2.1 (chord_graph lt col)
    rw [k.height_as_affine] at lower upper le
    obtain ⟨w,hgt,at_⟩ := chord
    exact ⟨w,le.trans ((edgeHeight_ge_in_slab lt lower.le upper.le col).trans hgt),at_⟩
  have outside : view.Outside p.1 := by
    rcases lt_or_ge p.1 (lo.eval τ).1 with lt|le
    · exact .inl ⟨_,tst.left,lt⟩
    exact .inr ⟨_,tst.right,lt_of_not_ge (fun h => col ⟨le,h⟩)⟩
  exact (tst.valid.outside_closure outside).mp hp.1

theorem Buried.clipped {p : Point} (buried : Buried lo a.pivot hi)
    (lay : HistoricalLayout x root I K u h) (edit : PerturbedEdit I K b p pkt J G flip)
    (span : ∃ l r, x.lane b = l ++ lo :: a.pivot :: hi :: r)
    (ptr : a.pivot.addr = u p) :
    ∀ᶠ τ in levels, ∀ d,
      clippedRegion (upperClosure ((painted τ J G).side d).toFinset) (x.family τ d) =
      clippedRegion (upperClosure ((painted τ I K).side d).toFinset) (x.family τ d) := by
  obtain ⟨_,_,_,live,_⟩ := lay.physical
  have point : a.pivot.point = real K b p := by
    obtain ⟨left,right,eq⟩ := span
    have mp : a.pivot ∈ x.all := inAll (b:=b) (by simp [eq])
    obtain ⟨v,m,pt,addr⟩ := lay.logical.names p edit.pivot.1
    have nd := live.graph.unique
    simp only [Data.ids,List.nodup_cons,List.nodup_append] at nd
    have same := List.inj_on_of_nodup_map nd.2.1.1.1.1 mp (inAll m) (ptr.trans addr.symm)
    rw [same,pt,edit.pivot.2.1]
  filter_upwards [lay.logical.cert,edit.geometry] with τ cert call
  obtain ⟨step,gone,_⟩ := call
  intro d
  by_cases eq : d = b
  · subst d
    have eval : a.pivot.eval τ = TieBookWrapper.winner τ I K p := by
      rw [Loc.eval,point,TieBookWrapper.winner,Function.comp_apply,Tie.key,edit.pivot.2.1]
      cases b <;> by_cases m : p ∈ K <;> simp [real,TaggedPoint.eval,Tie.mark,m]
    rw [←eval] at step gone
    obtain ⟨_,test,_⟩ := makeView (cert.directions b) span step gone
    exact fixed_region (B:=painted τ J G) test (ticket_shrink step b) buried live.graph
  rw [ticket_other step eq]

theorem Buried.chains {p : Point} (buried : Buried lo a.pivot hi)
    (lay : HistoricalLayout x root I K u h) (edit : PerturbedEdit I K b p pkt J G flip)
    (model : Forecast x y I J K G b flip a lo hi pkt vs) (ptr : a.pivot.addr = u p) :
    ∀ᶠ τ in levels, ∀ d,
      ClippedChain ((painted τ J G).side d).toFinset (y.family τ d) =
      ClippedChain ((painted τ I K).side d).toFinset (x.family τ d) := by
  obtain ⟨pre,tail,lane,_⟩ := model.span
  filter_upwards [buried.clipped lay edit ⟨pre,tail,lane⟩ ptr] with τ eq
  intro d
  rw [ClippedChain,ClippedChain,buried.family model,eq]

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
