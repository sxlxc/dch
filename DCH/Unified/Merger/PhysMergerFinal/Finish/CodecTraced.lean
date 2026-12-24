module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecOwnerCells
import Mathlib.Tactic

/-! A current typed cell certifies that the stored vertex and both endpoints of its line still occur in the input. -/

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
variable {e : BoundRec} {line : Line} {H : Finset Shortcut}

def Traced (τ : Params) (A : Inputs) (e : BoundRec) : Prop :=
  e.vertex.eval τ ∈ A.points ∧ ∀ l ∈ e.line,
    l.a.eval τ ∈ A.points ∧ l.b.eval τ ∈ A.points ∧
      (e.kind = .equality ∨ (e.kind = .established ∧ ∃ v ∈ l.hitA, True))

theorem trace_match {d' : Bool} {end_ : SiteEnd S T H}
    (inside : S ⊆ A.points) (outside : T ⊆ A.points)
    (m : e.matches τ d' end_) : Traced τ A e := by
  cases end_ with
  | equality eq =>
    obtain ⟨kind,vertex,l,ml,edge,_⟩ := m
    refine ⟨?_,?_⟩
    · rw [vertex]
      split
      · exact inside (upperVertices_subset _ eq.edge.1)
      exact inside (upperVertices_subset _ eq.edge.2.1)
    intro r mr
    cases Option.some.inj (ml.symm.trans mr)
    exact ⟨outside (upperVertices_subset _ edge.1),
      outside (upperVertices_subset _ edge.2.1),.inl kind⟩
  | selected c =>
    obtain ⟨kind,vertex,l,ml,edge,base,q,hit,_⟩ := m
    refine ⟨by rw [vertex];exact inside (upperVertices_subset _ c.rays.vertex),?_⟩
    intro r mr
    cases Option.some.inj (ml.symm.trans mr)
    exact ⟨inside (upperVertices_subset _ edge.1),inside (upperVertices_subset _ edge.2.1),
      .inr ⟨kind,q,hit,trivial⟩⟩

private theorem paired {α : Type} {R : α → SiteData → Prop} {xs : List α} {ss : List SiteData}
    (rel : List.Forall₂ R xs ss) (mem : z ∈ ss) : ∃ y, R y z := by
  induction rel with
  | nil => cases mem
  | cons h _ ih =>
    rcases List.mem_cons.mp mem with rfl|m
    · exact ⟨_,h⟩
    exact ih m

theorem traced (logic : Logical x I K u) (site : z ∈ x.archive d) (ends : e ∈ [z.lo,z.hi]) :
    ∀ᶠ τ in levels, Traced τ (painted τ I K) e := by
  filter_upwards [logic.cert,History.from_logical logic (!d)] with τ cert pair
  have sub (d) : ((painted τ I K).side d).toFinset ⊆ (painted τ I K).points :=
    fun _ m => Tie.side_in (List.mem_toFinset.mp m)
  have p : e = z.lo ∨ e = z.hi := by simpa using ends
  cases key : z.owner with
  | some o =>
    obtain ⟨_,_,_,_,_,_,_,low,high,_⟩ := (cert.directions d).crossings _ site o key
    rcases p with rfl|rfl
    · exact trace_match (sub d) (sub (!d)) low
    exact trace_match (sub (!d)) (sub d) high
  | none =>
    obtain ⟨pair⟩ := pair
    rw [Bool.not_not] at pair
    obtain ⟨_,low⟩ := paired pair.ordinary (plain_iff site key)
    rcases p with rfl|rfl
    · exact trace_match (sub d) (sub (!d)) low.low
    exact trace_match (sub d) (sub (!d)) low.high

private theorem past_absent {v : SpliceView} (edit : v.Valid S T) : v.old∉T := by
  let A := v.prefixPart++v.leftEnd.toList
  let B := v.rightEnd.toList++v.suffixPart
  have ordered : (A++v.old::B).Pairwise (fun i j : Point => i.1<j.1) := by simpa [A,B,SpliceView.oldList,List.append_assoc] using edit.before.increasing
  have before : v.old∉A := fun mem => ((List.pairwise_append.mp ordered).2.2 v.old mem v.old List.mem_cons_self).false
  have after : v.old∉B := fun mem => ((List.pairwise_cons.mp (List.pairwise_append.mp ordered).2.1).1 _ mem).false
  have fresh : v.old∉v.fresh := fun mem => edit.freshInputs _ mem (upperVertices_subset _ edit.old_vertex)
  intro mem
  have live : v.old∈A++v.fresh++B := by simpa only [A,B,SpliceView.newList,List.append_assoc] using (edit.after.inputs _).mpr mem
  simp only [List.mem_append,before,after,fresh,or_self] at live

include w
theorem Repaired.absent : ∀ᶠ τ in levels, a.pivot.eval τ ∉ (painted τ J G).points := by
  have inside := w.prepared.inside
  obtain ⟨_,_,_,_,_,_,post⟩ := inside.slab
  filter_upwards [post.tests inside.call,inside.call.geometry] with τ tests call
  obtain ⟨view,tst,_⟩ := tests
  have no : a.pivot.eval τ ∉ ((painted τ J G).side b).toFinset := by
    rw [←tst.old]
    exact past_absent tst.valid
  have old : a.pivot.eval τ ∈ ((painted τ I K).side b).toFinset := by
    rw [←tst.direction.source]
    exact List.mem_toFinset.mpr (List.mem_map_of_mem (tst.lane (by simp)))
  have other : a.pivot.eval τ ∉ ((painted τ J G).side (!b)).toFinset := by
    rw [ticket_other call.1 (by simp : (!b) ≠ b)]
    intro m
    exact (Bool.not_eq_self b).mp (side_for call.1.apart m old)
  intro m
  cases b
  · exact (Finset.mem_union.mp m).elim no other
  exact (Finset.mem_union.mp m).elim other no

theorem Repaired.retain (mv : v ∈ x.all) (ne : v ≠ a.pivot) : v ∈ y.all := by
  have keep : ∀ d, v ∈ x.lane d → v ∈ y.all := by
    intro d m
    by_cases e : d = b
    · apply inAll (b:=b)
      subst d
      rw [w.splice]
      exact List.mem_flatMap.mpr ⟨_,m,by simp [growLane,ne]⟩
    have opp : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
    subst d
    apply inAll (b:=!b)
    rwa [w.prepared.model.other]
  exact (List.mem_append.mp mv).elim (keep false) (keep true)

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
