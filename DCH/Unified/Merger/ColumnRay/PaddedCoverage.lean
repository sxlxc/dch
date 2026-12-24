module
public import DCH.Unified.Merger.ColumnRay.PaddedVertical
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay.Exact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open PerturbCmp
open scoped Classical

open Overlay Filter
variable {s : StoreCol} {τ : Params} {z : Point} {vs : List Loc} {o f : Rows}
  {phi : ℕ} {U : Finset Point} {x : Data} {b : Bool}

private theorem transition (ys : List Loc) (u : Loc) (le : (u.eval τ).1 ≤ z.1)
    (above : ∃ y ∈ ys, z.1 < (y.eval τ).1) :
    ∃ v : Window, v.all = u :: ys ∧ (v.l.eval τ).1 ≤ z.1 ∧
      z.1 < (v.r.eval τ).1 := by
  induction ys generalizing u with
  | nil => simp at above
  | cons y ys ih =>
    by_cases gt : z.1 < (y.eval τ).1
    · exact ⟨⟨[],u,y,ys⟩,rfl,le,gt⟩
    obtain ⟨v,eq,l,r⟩ := ih y (le_of_not_gt gt) (by
      obtain ⟨z,m,h⟩ := above
      exact ⟨z,(List.mem_cons.mp m).resolve_left (by rintro rfl;contradiction),h⟩)
    exact ⟨{v with before := u :: v.before},congrArg (u :: ·) eq,l,r⟩

def Spans (vs : List Loc) (τ : Params) (z : Point) :=
  (∃ u ∈ vs, (u.eval τ).1 ≤ z.1) ∧ (∃ y ∈ vs, z.1 < (y.eval τ).1)

theorem bracket_exists (ord : vs.Pairwise (fun a b => (a.eval τ).1 < (b.eval τ).1))
    (span : Spans vs τ z) : ∃ v : Window, v.all = vs ∧ Bracket τ v z := by
  obtain ⟨⟨u,mu,low⟩,y,my,gt⟩ := span
  cases vs with
  | nil => contradiction
  | cons a ys =>
    have le : (a.eval τ).1 ≤ z.1 := by
      rcases List.mem_cons.mp mu with rfl|m
      · exact low
      exact le_trans (le_of_lt ((List.pairwise_cons.mp ord).1 u m)) low
    obtain ⟨v,eq,l,r⟩ := transition (z:=z) ys a le
      ⟨y,(List.mem_cons.mp my).resolve_left (by rintro rfl;exact gt.not_ge le),gt⟩
    exact ⟨v,eq,by rwa [eq],l,r⟩

/-- Extract the proof witnesses for a query anywhere inside a contiguous
chain slice. Neither the window nor the bracketing edge is a machine input. -/
theorem covered {pre post : List Loc} (live : Direct.Live x f b)
    (cut : x.lane b = pre ++ vs ++ post) (chain : (x.lane b).map (Loc.eval τ) = UpperChain U)
    (tree : Padded s vs phi o) (heap : s.heap = o ∪ f) (sep : o.Disjoint f)
    (span : Spans vs τ z) :
    ∃ v : Window, v.all = vs ∧ Ready s v phi o f ∧ Bracket τ v z ∧
      (⟨v.l.eval τ,v.r.eval τ⟩ : Overlay.Edge) ∈ edges (UpperChain U) := by
  have ord := upperChain_increasing U
  rw [←chain,List.pairwise_map] at ord
  have sub : vs.Sublist (x.lane b) := by
    rw [cut];exact (List.sublist_append_right pre vs).trans (List.sublist_append_left _ _)
  obtain ⟨v,eq,h⟩ := bracket_exists (ord.sublist sub) span
  refine ⟨v,eq,⟨by rwa [eq],heap,sep,?_⟩,h,?_⟩
  · intro u m
    have mem := sub.subset (eq ▸ m)
    obtain ⟨_,_,e⟩ := List.append_of_mem mem
    obtain ⟨row,lk,_,pay,_⟩ := live.row e
    exact ⟨⟨row,lk,pay⟩,live.cache _ mem⟩
  have path : UpperChain U = ((pre++v.before).map (Loc.eval τ)) ++
      v.l.eval τ :: v.r.eval τ :: (v.after_++post).map (Loc.eval τ) := by
    simp [←chain,cut,←eq,Window.all,Window.left,Window.right]
  rw [path,edges_append];exact List.mem_append_right _ List.mem_cons_self

theorem slice_signs (w : Bool) (q : Query) (vs : List Loc) :
    ∀ᶠ τ in levels, (∀ a ∈ vs, XSign w q τ a) ∧ ∀ a ∈ vs, ∀ b ∈ vs, SideSign w q τ a b := by
  apply Filter.Eventually.and
  · apply (eventually_all_finite vs.finite_toSet).mpr
    intro a _
    filter_upwards [signs w q ⟨[],a,a,[]⟩] with τ h using h.1 a (by simp [Window.all,Window.left])
  apply (eventually_all_finite vs.finite_toSet).mpr
  intro a _
  apply (eventually_all_finite vs.finite_toSet).mpr
  intro b _
  filter_upwards [signs w q ⟨[],a,b,[]⟩] with τ h using h.2

end DCH.Unified.Merger.ColumnRay.Exact
