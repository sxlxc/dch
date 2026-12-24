module

public import DCH.Merger.BandCollection
public import DCH.Merger.HistoricalShape
public import DCH.Merger.StaticState
import Mathlib.Tactic

/-! Phase initialization when the chains have no common column. Two pairs
of extreme columns suffice, including empty or disappearing domains. In
this branch both directional archives and the complete equality report
are empty. The same certificate can service any later shrinking edit. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Reestablish
open Set Overlay
open scoped Classical

structure Range where
  lo : ℝ
  hi : ℝ

def range (xs : List Point) : Option Range := do
  let first ← xs.head?
  let last ← xs.getLast?
  return ⟨first.1,last.1⟩

/-- The endpoint accessors are the cached fields of the two input chains.
There are two null tests followed by at most two scalar comparisons. -/
def exterior : Option Range → Option Range → Bool
  | some a,some b => decide (a.hi<b.lo ∨ b.hi<a.lo)
  | _,_ => true

theorem range_correct {S : Finset Point} {x : ℝ} :
    Spans (UpperChain S) x ↔ ∃ r, range (UpperChain S)=some r ∧ x∈Icc r.lo r.hi := by
  let A := UpperChain S
  by_cases empty : A=[]
  · change Spans A x ↔ ∃ _,range A=_ ∧ _;simp [empty,range,Spans]
  let p := A.head empty
  let q := A.getLast empty
  have first : A.head?=some p := List.head?_eq_some_head empty
  have last : A.getLast?=some q := List.getLast?_eq_some_getLast empty
  have coords : range A=some ⟨p.1,q.1⟩ := by simp [range,first,last]
  change Spans A x ↔ ∃ _,range A=_ ∧ _
  simp only [coords,Option.some.injEq,exists_eq_left']
  have order := (upperChain_increasing S).imp (fun h => h.le)
  constructor
  · rintro ⟨⟨a,ha,ax⟩,b,hb,xb⟩
    exact ⟨(order.rel_head_of_rel_head_head ha le_rfl).trans ax,xb.trans (order.rel_getLast_of_rel_getLast_getLast hb le_rfl)⟩
  · rintro ⟨a,b⟩;exact ⟨⟨p,List.head_mem empty,a⟩,q,List.getLast_mem empty,b⟩

def NoColumn (S T : Finset Point) := ∀ x,Spans (UpperChain S) x → ¬Spans (UpperChain T) x

theorem range_order {S : Finset Point} {a} (ok : range (UpperChain S)=some a) : a.lo≤a.hi := by
  unfold range at ok
  obtain ⟨p,first,q,last,rfl⟩ := (by simpa [Option.bind_eq_some_iff] using ok :
    ∃ p,(UpperChain S).head?=some p ∧ ∃ q,(UpperChain S).getLast?=some q ∧ (⟨p.1,q.1⟩ : Range)=a)
  have lo := (endpoint_spec true p).mp first
  exact lo.2 q (upperVertices_subset _ (mem_upperChain.mp (List.mem_of_mem_getLast? last)))

theorem exterior_correct (S T : Finset Point) :
    exterior (range (UpperChain S)) (range (UpperChain T))=true ↔ NoColumn S T := by
  unfold NoColumn
  simp_rw [range_correct]
  cases ha : range (UpperChain S) with
  | none => simp [exterior]
  | some a =>
    cases hb : range (UpperChain T) with
    | none => simp [exterior]
    | some b =>
      simp only [exterior,decide_eq_true_eq,Option.some.injEq,exists_eq_left']
      constructor
      · intro separate x hx hy;rcases separate with ab|ba <;> exact (by rcases hx with ⟨l,r⟩;rcases hy with ⟨p,q⟩;linarith)
      · intro no;by_contra! overlap
        exact no (max a.lo b.lo) ⟨le_max_left ..,max_le (range_order ha) overlap.1⟩
          ⟨le_max_right ..,max_le overlap.2 (range_order hb)⟩

theorem noColumn_iff (S T : Finset Point) : NoColumn S T ↔ Disjoint (upperClosure S) (upperClosure T) := by
  rw [Set.disjoint_left]
  constructor
  · intro h p s t;exact h p.1 (closure_iff_roof.mp s).1 (closure_iff_roof.mp t).1
  · intro h x a b
    let y := min (roof (UpperChain S) x) (roof (UpperChain T) x)
    exact h (a:=(x,y)) (closure_iff_roof.mpr ⟨a,min_le_left ..⟩) (closure_iff_roof.mpr ⟨b,min_le_right ..⟩)

structure Outside (S T : Finset Point) : Prop where
  separate : NoColumn S T

theorem Outside.symm {S T} (ok : Outside S T) : Outside T S := ⟨fun x t s => ok.separate x s t⟩

theorem Outside.shrink {S V T : Finset Point} (ok : Outside S V) (shrunk : upperClosure T⊆upperClosure V) : Outside S T :=
  ⟨(noColumn_iff S T).mpr (((noColumn_iff S V).mp ok.separate).mono_right shrunk)⟩

theorem Outside.no_selected {S T} (ok : Outside S T) {H : Finset Shortcut} (p : PointCertificate S T H) : False :=
  Set.disjoint_left.mp ((noColumn_iff _ _).mp ok.separate) p.rays.vertex.1 (interior_subset p.inside).1

theorem Outside.maximal {S T} (ok : Outside S T) (H : Finset Shortcut) :
    PointCertificate.Maximal (∅ : Finset (PointCertificate S T H)) :=
  ⟨by simp,fun c => (ok.no_selected c).elim⟩

theorem Outside.no_meeting {S T} (ok : Outside S T) (p : Point) : ¬(p∈upperHull S ∧ p∈upperHull T) := by
  intro ⟨s,t⟩
  have toClosed {Q : Finset Point} (f : p∈upperHull Q) : p∈upperClosure Q := by
    have c := frontier_subset_closure f
    rwa [(isClosed_upperClosure Q).closure_eq] at c
  exact Set.disjoint_left.mp ((noColumn_iff _ _).mp ok.separate) (toClosed s) (toClosed t)

theorem Outside.no_edge {S T} (ok : Outside S T) {H : Finset Shortcut} (e : EdgeEquality S T H) : False := by
  have closed := frontier_subset_closure e.facing
  have outer := closure_mono (show clippedRegion (upperClosure T) H⊆upperClosure T from inter_subset_left) closed
  rw [(isClosed_upperClosure T).closure_eq] at outer
  exact Set.disjoint_left.mp ((noColumn_iff _ _).mp ok.separate) e.inner outer

theorem Outside.gates_nil {S T} (ok : Outside S T) : gates (UpperChain S) (UpperChain T)=[] :=
  List.eq_nil_iff_forall_not_mem.mpr (fun g hg => ok.no_meeting g.point (Exterior.gate_contact hg))

theorem Outside.streaks_nil {S T} (ok : Outside S T) : Exterior.collection (UpperChain S) (UpperChain T)=[] := by
  have no : Exterior.tipInside (UpperChain S) (UpperChain T) true=none := by
    cases e : Exterior.tipInside (UpperChain S) (UpperChain T) true with
    | none => rfl
    | some x =>
      obtain ⟨tip,inside⟩ := Exterior.tipInside_spec.mp e
      exact (Set.disjoint_left.mp ((noColumn_iff _ _).mp ok.separate) ((endpoint_spec _ _).mp tip).1.1 (interior_subset inside)).elim
  simp [Exterior.collection,ok.gates_nil,Exterior.containedBand,no]

/-- The ordinary static public representation for the locally computed
union hull when both reestablishment phases return the empty certificate. -/
theorem Outside.static {I : Inputs} (ok : Outside I.left.toFinset I.right.toFinset) {visible : List Point}
    (hull : visible=I.visible) : (StaticState.mk visible [] [] []).Correct I := by
  refine ⟨hull,fun p => ⟨fun ⟨_,h,_⟩ => (List.not_mem_nil h).elim,fun hits => (ok.no_meeting p hits).elim⟩,⟨[],by simpa using ok.maximal ∅,rfl⟩,⟨[],by simpa using ok.symm.maximal ∅,rfl⟩⟩

theorem replace_exterior {I : Inputs} {d p L} (old : Outside I.left.toFinset I.right.toFinset)
    (edit : LegalReplace I d p L) : Outside (I.replace d p L).left.toFinset (I.replace d p L).right.toFinset := by
  cases d with
  | false => exact (old.symm.shrink edit.shrinking).symm
  | true => exact old.shrink edit.shrinking

end DCH.Merger.Reestablish
