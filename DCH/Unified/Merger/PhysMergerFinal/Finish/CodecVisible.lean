module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecContact
import Mathlib.Tactic

/-! Every new edge carrying an equality was already present before the edit. Edges internal to the replacement lie strictly above its covering chord. -/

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


private theorem inner_pair (h : Consecutive ((lo :: vs) ++ hi :: tail) l r) :
    Consecutive (hi::tail) l r ∨ l ∈ lo::vs ∧ r ∈ vs ++ [hi] := by
  induction vs generalizing lo with
  | nil =>
    rcases cons_pair.mp h with ⟨e,_,hr⟩|m
    · exact .inr ⟨List.mem_singleton.mpr e,List.mem_singleton.mpr (List.cons.inj hr).1.symm⟩
    exact .inl m
  | cons u vs ih =>
    rcases cons_pair.mp h with ⟨e,_,hr⟩|m
    · exact .inr ⟨List.mem_cons.mpr (.inl e),List.mem_cons.mpr (.inl (List.cons.inj hr).1.symm)⟩
    exact (ih m).imp_right fun ⟨a,b⟩ => ⟨List.mem_cons_of_mem _ a,List.mem_cons_of_mem _ b⟩

theorem restored_pair (v : Loc)
    (h : Consecutive ((pre ++ [lo]) ++ vs ++ hi :: tail) l r) :
    Consecutive (pre ++ lo :: v :: hi :: tail) l r ∨ l ∈ lo::vs ∧ r ∈ vs ++ [hi] := by
  induction pre with
  | nil =>
    rw [List.nil_append] at h
    exact (inner_pair h).imp_left fun m => appended_pair [lo,v] m
  | cons p pre ih =>
    rw [List.cons_append,List.cons_append,List.cons_append,cons_pair] at h
    rw [List.cons_append,cons_pair]
    rcases h with ⟨rfl,t,h⟩|m
    · left;left;refine ⟨rfl,?_⟩
      cases pre <;> simp at h ⊢ <;> tauto
    exact (ih m).imp_left Or.inr

def NoNew (A B : Inputs) :=
  ∀ d, ∀ e : EdgeEquality (B.side d).toFinset (B.side (!d)).toFinset ∅,
    e.point ∈ upperClosure (B.side (!d)).toFinset →
    Adjacent (upperVertices (A.side d).toFinset) e.l e.r

theorem Prepared.noNew (prep : Prepared root I J K G u b p pkt h g x y a lo hi vs done_) :
    ∀ᶠ τ in levels, NoNew (painted τ I K) (painted τ J G) := by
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
  intro d e meet
  obtain ⟨l,r,pair,el,er⟩ := from_adjacent (now.1 d).order e.edge
  have keep (pair : Consecutive (x.lane d) l r) :
      Adjacent (upperVertices ((painted τ I K).side d).toFinset) e.l e.r := by
    rw [←el,←er]
    exact pair.eval ((past.2.1.directions d).source.trans (past.1.legal.side_canonical d))
  by_cases eq : d = b
  · subst d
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
  have same : y.lane d = x.lane d := by
    rw [show d = !b by cases d <;> cases b <;> first | rfl | contradiction,model.other]
  rw [same] at pair
  exact keep pair

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
