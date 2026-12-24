module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecLogical
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecPinFrame
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinCoverage
import Mathlib.Tactic

/-! Every pin needed after a deep edit was already required at a surviving vertex. -/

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


include w

theorem Repaired.pinned_required (m : v ∈ y.lane d)
    (c : Certificate τ B (Codec.candidate x y ll rr stream))
    (same : ClippedChain (B.side d).toFinset (y.family τ d) =
      ClippedChain (A.side d).toFinset (x.family τ d))
    (pin : PinnedVertex τ B (Codec.candidate x y ll rr stream) d v) :
    v ∈ x.lane d ∧ PinnedVertex τ A x d v ∧ v ≠ a.pivot := by
  let data := Codec.candidate x y ll rr stream
  have inside := w.prepared.inside
  have fresh := inside.buried.fresh inside.layout w.prepared.model inside.call.pivot.2.2.2
  obtain ⟨pre,tail,prior,next⟩ := w.prepared.model.span
  obtain ⟨_,_,_,live,_⟩ := inside.layout.physical
  obtain ⟨i,key⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr inside.buried.marked)
  have mp : a.pivot ∈ x.lane b := by simp [prior]
  have old := live.graph.shortcut _ (inAll mp) i key
  rw [lane_side live.graph mp] at old
  obtain ⟨cut,mc,rfl⟩ := List.mem_map.mp old
  have high (isnew : v ∈ vs) (lane : v ∈ y.lane b) :
      v.eval τ ∉ ClippedChain (B.side b).toFinset (y.family τ b) := by
    have exists_ : cut ∈ data.cuts b := by change cut ∈ y.cuts b;rw [w.cuts];exact mc
    obtain ⟨k,ev,lt⟩ := ((c.directions b).owners _ lane _ exists_).mp ((fresh v isnew).trans key)
    have mk : k ∈ y.family τ b := List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨cut,exists_,ev⟩)
    exact fun yes => lt.not_ge ((mem_clippedRegion.mp yes.1).2 k mk)
  rcases pin with clear|⟨c,mc,u,pair,ne,marked⟩
  · change v.eval τ ∈ ClippedChain (B.side d).toFinset (y.family τ d) at clear
    have off : d = b → v ∉ vs := by rintro rfl mv;exact high mv m clear
    exact ⟨(w.parts m).elim And.left (fun h => (off h.1 h.2).elim),.inl (same ▸ clear),
      (w.parts m).elim And.right (fun h => (off h.1 h.2).elim)⟩
  change c ∈ y.cuts d at mc
  rw [w.cuts] at mc
  change Consecutive (y.lane d) u v at pair
  by_cases side : d = b
  · subst d
    have off : u.shortcut ≠ v.shortcut := fun eq => ne (eq.trans marked)
    have keep : Consecutive (x.lane b) u v := by
      rw [prior]
      rw [next] at pair
      refine (restored_pair a.pivot pair).resolve_right ?_
      rintro ⟨mu,mv⟩
      have one : u.shortcut = a.pivot.shortcut :=
        (List.mem_cons.mp mu).elim (fun e => e.symm ▸ inside.buried.left) (fresh _)
      have two : v.shortcut = a.pivot.shortcut :=
        (List.mem_append.mp mv).elim (fresh _)
          (fun e => (List.mem_singleton.mp e).symm ▸ inside.buried.right)
      exact off (one.trans two.symm)
    refine ⟨keep.mem.2,.inr ⟨c,mc,u,keep,ne,marked⟩,?_⟩
    intro hEq
    subst v
    have nd := List.Nodup.of_map Loc.node (TaggedLane.Tagged.nd (xs:=x.lane b) (live.graph.lanes b).tagged)
    have prev := SpineCore.unique_before (a:=pre++[lo]) (b:=hi::tail) nd (by simpa using prior) keep
    have same : lo = u := by simpa using prev
    subst u
    exact off inside.buried.left
  have opp : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
  rw [opp,w.prepared.model.other,←opp] at pair
  exact ⟨pair.mem.2,.inr ⟨c,mc,u,pair,ne,marked⟩,(w.parts m).elim And.right (fun k => (side k.1).elim)⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
