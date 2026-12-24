module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecCanopy
import Mathlib.Tactic

/-! Extract the common shortcut and the old raw edges from the executed edit. -/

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
open Start.Bridge
open DCH.Merger.Physical
open DisjointCoreBack LocalSearch GuardWindowBridge Schedule
open DCH.JoinDelete.Physical (Directory)
open DisjointCoreCreate.Bridge (Consecutive from_adjacent)
open Set Overlay
variable {b : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params} {p : Point} {k : ℕ}
  {A B : Inputs} {S T : Finset Point} {o : OwnerRec} {z : SiteData}
  {src dst : Loc} {item : Event} {done_ q : Heap} {D : Directory} {u' : Name}
  {k₁ k₂ : ℕ} {s t : Whole} {win : Hull.Window} {ll rr : Option Refit}
  {stream : List Loc} {α β : ℕ} {idx : IncidentRec} {tab : IncidentTable}
  (w : Repaired root I J K G u b p pkt h g f s t x y a lo hi vs done_ k₁ k₂ ll rr win)


open Historical

theorem Prepared.recover (prep : Prepared root I J K G u b p pkt h g x y a lo hi vs done_) :
    ∀ᶠ τ in levels, ∀ (H : Finset Shortcut), ∀ e : EdgeEquality ((painted τ J G).side b).toFinset
      ((painted τ J G).side (!b)).toFinset H, e.point ∈ upperClosure ((painted τ J G).side (!b)).toFinset →
      Adjacent (upperVertices ((painted τ I K).side b).toFinset) e.l e.r := by
  have lay := prep.inside.layout
  have buried := prep.inside.buried
  have model := prep.model
  have fresh := buried.fresh lay model prep.inside.call.pivot.2.2.2
  obtain ⟨_,_,_,live,_⟩ := lay.physical
  obtain ⟨pre,tail,prior,next⟩ := model.span
  obtain ⟨i,key⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr buried.marked)
  have mp : a.pivot ∈ x.lane b := by simp [prior]
  have old := live.graph.shortcut _ (inAll mp) i key
  rw [lane_side live.graph mp] at old
  obtain ⟨c,mc,rfl⟩ := List.mem_map.mp old
  obtain ⟨z,mz,addr,_⟩ := buried.cut model mc
  filter_upwards [lay.logical.geometry,model.exact,prep.guard.2.2] with τ past spec now
  intro H e meet
  obtain ⟨l,r,pair,el,er⟩ := from_adjacent (now.1 b).order e.edge
  have keep (pair : Consecutive (x.lane b) l r) :
      Adjacent (upperVertices ((painted τ I K).side b).toFinset) e.l e.r := by
    rw [←el,←er]
    exact pair.eval ((past.2.1.directions b).source.trans (past.1.legal.side_canonical b))
  have edge := pair.eval (now.1 b).order
  have both := pair.mem
  rw [next] at pair
  rcases restored_pair a.pivot pair with before|⟨ml,mr⟩
  · rw [←prior] at before
    exact keep before
  obtain ⟨geo,_,own⟩ := spec b
  have hl : l.shortcut = a.pivot.shortcut := by
    rcases List.mem_cons.mp ml with rfl|m
    · exact buried.left
    exact fresh _ m
  have hr : r.shortcut = a.pivot.shortcut := by
    rcases List.mem_append.mp mr with m|m
    · exact fresh _ m
    rw [List.mem_singleton.mp m]
    exact buried.right
  obtain ⟨k,ev,high⟩ := (own l both.1 z mz).mp
    (hl.trans (key.trans (congrArg some addr.symm)))
  obtain ⟨_,ev',high'⟩ := (own r both.2 z mz).mp
    (hr.trans (key.trans (congrArg some addr.symm)))
  obtain rfl := Option.some.inj (ev.symm.trans ev')
  have mk : k ∈ y.family τ b := List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨z,mz,ev⟩)
  exact (no_meet (geo.active _ mk).2 high high' edge e meet (.inl el)).elim

include w
theorem Repaired.covers :
    ∀ᶠ τ in levels,
      ∃ view : SpliceView, Nonempty (History.GuardAt τ I J K G b x a lo hi view) ∧
        Cover ((painted τ J G).side (!b)).toFinset ((painted τ I K).side b).toFinset
          ((painted τ J G).side b).toFinset (x.family τ b) (x.family τ (!b)) view
          (lo.eval τ) (hi.eval τ) := by
  have inside := w.prepared.inside
  obtain ⟨_,_,_,_,_,_,post⟩ := inside.slab
  obtain ⟨_,_,_,live,_⟩ := post.input
  obtain ⟨pre,tail,span,_⟩ := w.prepared.model.span
  have mp : a.pivot ∈ x.lane b := by simp [span]
  obtain ⟨i,key⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr inside.buried.marked)
  have old := live.graph.shortcut _ (inAll mp) i key
  rw [lane_side live.graph mp] at old
  obtain ⟨c,mc,rfl⟩ := List.mem_map.mp old
  have mask := inside.buried.clipped inside.layout inside.call ⟨pre,tail,span⟩ post.pivot
  filter_upwards [post.witness,post.logical.cert,w.prepared.recover,mask] with τ wit cert recover same
  obtain ⟨view,_,_,guard,_,_⟩ := wit
  have facts := guard.facts
  have dir := cert.directions b
  obtain ⟨line,ev,mk⟩ := cut_eval dir mc
  have high {v : Loc} (mv : v ∈ x.lane b) (link : v.shortcut = a.pivot.shortcut) :
      line.height (v.eval τ).1 < (v.eval τ).2 := by
    obtain ⟨_,eq,lt⟩ := (dir.owners _ mv _ mc).mp (link.trans key)
    obtain rfl := Option.some.inj (eq.symm.trans ev)
    exact lt
  refine ⟨view,⟨guard⟩,facts.valid,facts.west,facts.east,same b,guard.pair.strip.toGeometry,
    ⟨facts.gp,facts.dis,fun h m => (facts.cuts h m).shrink Subset.rfl facts.shrink,
      fun h m => (facts.rev h m).shrink facts.shrink Subset.rfl⟩,
    ⟨line,mk,high (by simp [span]) inside.buried.left,high (by simp [span]) inside.buried.right⟩,?_,?_⟩
  · exact fun e => guard.pair.strip.toGeometry.cross guard.pair.strip.lo guard.pair.strip.hi
      e (guard.pair.range e)
  intro e
  apply recover _ e
  have front_ := (front_unchanged (fun h m => (facts.rev h m).shrink facts.shrink Subset.rfl)
    e.inner).mp e.facing
  exact (isClosed_upperClosure _).closure_eq ▸ front_.1

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
