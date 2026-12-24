module
public import DCH.Unified.Merger.SpineFront.Layout
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

variable {x data : Data} {I J : Inputs} {u : Name} {p : Point} {root : ℕ} {h ext : Heap}
  {τ : Params} {k : Shortcut}

def FixedCutEndpoints (x : Data) (h : Heap) :=
  ∀ d, ∀ c ∈ x.cuts d, ∃ v ∈ x.lane d, ∃ w ∈ x.lane d,
    v.point = c.left.point ∧ w.point = c.right.point ∧
    ∃ row, h.lookup c.addr = some row ∧ row 8 = .ptr v.cache ∧ row 9 = .ptr w.cache

/-- Just the right-lane consequences of the requested output. Only inclusion
of surviving lines is needed, even if additional cuts could be installed. -/
structure Surviving (x data : Data) (J : Inputs) (ext : Heap) : Prop where
  lane : (data.lane true).map Loc.point = source J ∅ true
  endpoints : FixedCutEndpoints data ext
  keep : ∀ᶠ τ in levels, ∀ k ∈ x.family τ true,
    k.effective (painted τ J ∅).right.toFinset → k ∈ data.family τ true

theorem endpoints_in_lane (ends : FixedCutEndpoints data ext) (m : k ∈ data.family τ true) :
    k.left ∈ (data.lane true).map (Loc.eval τ) ∧ k.right ∈ (data.lane true).map (Loc.eval τ) := by
  obtain ⟨c,mc,ev⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp m)
  obtain ⟨v,mv,w,mw,l,r,_⟩ := ends true c mc
  unfold SymbolicCreate.SymShortcut.evalOption at ev
  split at ev
  · cases Option.some.inj ev
    exact ⟨List.mem_map.mpr ⟨v,mv,congrArg (TaggedPoint.eval τ) l⟩,
      List.mem_map.mpr ⟨w,mw,congrArg (TaggedPoint.eval τ) r⟩⟩
  contradiction

theorem tip_survives {V T : Finset Point} {view : SpliceView}
    (valid : view.Valid V T) (eff : k.effective V)
    (vl : k.left ∈ upperVertices V) (vr : k.right ∈ upperVertices V)
    (tip : k.left = view.old ∨ k.right = view.old) :
    k.effective T ∧ (k.left ∉ T ∨ k.right ∉ T) := by
  obtain ⟨q,mq,above⟩ := eff
  have mid := (strict_iff_inside vl vr mq).mp above
  have ne : q ≠ view.old := by
    rcases tip with l|r
    · rw [←l];exact fun e => mid.1.ne (congrArg Prod.fst e.symm)
    rw [←r];exact fun e => mid.2.ne (congrArg Prod.fst e)
  have before := (valid.before.vertices q).mpr mq
  refine ⟨⟨q,(valid.after.vertices q).mp ?_,above⟩,
    tip.imp (fun e => by rw [e];exact CutList.removed_absent valid)
      (fun e => by rw [e];exact CutList.removed_absent valid)⟩
  simp only [SpliceView.oldList,List.mem_append,List.mem_singleton] at before
  simp only [SpliceView.newList,List.mem_append]
  tauto

theorem no_surviving (layout : Layout x root I u h) (chords : Chords x true) (tip : Tip x p)
    (edit : PerturbedEdit I ∅ true p [] J ∅ false) : ¬ Surviving x data J ext := by
  intro out
  obtain ⟨_,_,_,live,_⟩ := layout.physical
  obtain ⟨c,mc,atTip⟩ := tip
  obtain ⟨t,cert,call,keep,init⟩ := (layout.logical.cert.and
    (edit.geometry.and (out.keep.and (TieBookWrapper.initial J)))).exists
  obtain ⟨step,removed,_⟩ := call
  obtain ⟨v,ok,_,_,old,_⟩ := step.edit.splice_view step.legal removed
  rw [step.result] at ok
  have dir := cert.directions true
  obtain ⟨k,ev,mk⟩ := cut_eval dir mc
  obtain ⟨l,r,vl,vr⟩ := cut_vertices live.graph dir step.legal chords mc ev
  have eq : (real ∅ true p).eval t = v.old := by
    rw [old,TieBookWrapper.winner,Function.comp_apply,Tie.key,edit.pivot.2.1];rfl
  obtain ⟨act,off⟩ := tip_survives ok (dir.active k mk).1 vl vr
    (atTip.imp (fun e => l.trans ((congrArg (TaggedPoint.eval t) e).trans eq))
      (fun e => r.trans ((congrArg (TaggedPoint.eval t) e).trans eq)))
  obtain ⟨left,right⟩ := endpoints_in_lane out.endpoints (keep _ mk act)
  have lane : (data.lane true).map (Loc.eval t) = (painted t J ∅).side true := by
    rw [show Loc.eval t = TaggedPoint.eval t ∘ Loc.point from rfl,←List.map_map]
    change ((data.lane true).map Loc.point).map (TaggedPoint.eval t) = (PosState.painted t J ∅).side true
    rw [init,out.lane];rfl
  rw [lane] at left right
  exact off.elim (fun m => m (List.mem_toFinset.mpr left)) (fun m => m (List.mem_toFinset.mpr right))

end DCH.Unified.Merger.SpineFront
