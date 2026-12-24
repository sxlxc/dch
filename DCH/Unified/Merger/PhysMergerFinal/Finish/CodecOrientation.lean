module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecHiddenLine
import Mathlib.Tactic

/-! The edit under a shortcut preserves the original direction of every live ray. -/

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
variable {e : BoundRec} {line : Line}

private theorem paired {α : Type} {R : α → SiteData → Prop} {xs : List α} {ss : List SiteData}
    (rel : List.Forall₂ R xs ss) (mem : z ∈ ss) : ∃ y, R y z := by
  induction rel with
  | nil => cases mem
  | cons h _ ih =>
    rcases List.mem_cons.mp mem with rfl|m
    · exact ⟨_,h⟩
    exact ih m

include w
theorem Repaired.no_hidden (mz : z ∈ x.archive (!b)) (me : e ∈ [z.lo,z.hi])
    (est : e.kind = .established) (ml : line ∈ e.line)
    (left : l ∈ line.hitA) (right : r ∈ line.hitB) (pair : Consecutive (x.lane b) l r)
    (one : l.shortcut = a.pivot.shortcut) (two : r.shortcut = a.pivot.shortcut) : False := by
  have inside := w.prepared.inside
  obtain ⟨_,_,_,_,_,_,post⟩ := inside.slab
  obtain ⟨_,_,_,live,_⟩ := post.input
  obtain ⟨τ,⟨view,_,_,guard,_,_⟩,cert,pad⟩ := (post.witness.and
    (post.logical.cert.and (TieBookWrapper.padded post.logical.legal K))).exists
  have ends : e = z.lo ∨ e = z.hi := by simpa using me
  have plain : z.owner = none := by
    cases eq : z.owner with
    | none => rfl
    | some o =>
      obtain ⟨_,_,_,_,_,_,_,lo,hi,_⟩ := (cert.directions _).crossings _ mz o eq
      rcases ends with rfl|rfl
      · exact nomatch est.symm.trans lo.1
      exact nomatch est.symm.trans hi.1
  obtain ⟨_,match_⟩ := paired guard.pair.ordinary (plain_iff mz plain)
  obtain ⟨i,owner⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr inside.buried.marked)
  have old := live.graph.shortcut _ (inAll pair.mem.1) i (one.trans owner)
  rw [lane_side live.graph pair.mem.1] at old
  obtain ⟨c,mc,rfl⟩ := List.mem_map.mp old
  have dir := cert.directions b
  obtain ⟨chord,ev,mk⟩ := cut_eval dir mc
  have high {v : Loc} (mv : v ∈ x.lane b) (link : v.shortcut = a.pivot.shortcut) :
      chord.height (v.eval τ).1 < (v.eval τ).2 := by
    obtain ⟨_,eq,lt⟩ := (dir.owners _ mv _ mc).mp (link.trans owner)
    obtain rfl := Option.some.inj (eq.symm.trans ev)
    exact lt
  have adj := pair.eval (dir.source.trans (pad.legal.side_canonical b))
  rcases ends with rfl|rfl
  · exact no_hidden_contact (high pair.mem.1 one) (high pair.mem.2 two)
      mk adj match_.low est ml left right
  exact no_hidden_contact (high pair.mem.1 one) (high pair.mem.2 two)
    mk adj match_.high est ml left right

theorem Repaired.oriented (d : Bool) (site : z ∈ (Codec.candidate x y ll rr stream).archive d)
    (me : e ∈ [z.lo,z.hi]) (est : e.kind = .established) (ml : line ∈ e.line)
    (left : l ∈ line.hitA) (right : r ∈ line.hitB) :
    (Codec.candidate x y ll rr stream).segment (!d) l l r ∨
      ∃ c ∈ (Codec.candidate x y ll rr stream).cuts (!d), c.left = l ∧ c.right = r := by
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp site
  rcases w.prepared.inside.layout.logical.oriented d z mz e me est line ml l left r right with
    ⟨_,pair⟩ | cut
  · refine .inl ⟨rfl,?_⟩
    change Consecutive (y.lane (!d)) l r
    change Consecutive (x.lane (!d)) l r at pair
    by_cases side : d = b
    · subst d;rw [w.prepared.model.other];exact pair
    have opp : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
    subst d
    rw [Bool.not_not] at pair ⊢
    obtain ⟨pre,tail,before,after⟩ := w.prepared.model.span
    have prior := pair
    rw [before] at pair
    rw [after]
    refine (splice_pair vs pair).resolve_right ?_
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact w.no_hidden mz me est ml left right prior w.prepared.inside.buried.left rfl
    exact w.no_hidden mz me est ml left right prior rfl w.prepared.inside.buried.right
  right
  change ∃ c ∈ y.cuts (!d), _
  rwa [w.cuts]

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
