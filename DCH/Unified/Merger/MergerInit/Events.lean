module

public import DCH.Unified.Merger.MergerInit.Crossing
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

abbrev Segment := TaggedPoint × TaggedPoint
abbrev Event := SymX × Bool

def turn (a b c : TaggedPoint) := decidePred polyOrient ![a,b,c]

def rises (a b : Segment) : Bool :=
  turn b.1 b.2 a.1 == .gt && turn b.1 b.2 a.2 == .lt &&
  turn a.1 a.2 b.1 == .lt && turn a.1 a.2 b.2 == .gt

def crossing (a b : Segment) : Option Event :=
  if rises a b || rises b a then some (.meet a.1 a.2 b.1 b.2,rises a b) else none

def segments : List TaggedPoint → List Segment
  | [] => []
  | a::xs => (a,xs.headD a)::segments xs

def projectEdge (t : Params) (e : Segment) : Edge := ⟨e.1.eval t,e.2.eval t⟩

theorem project_segments (t : Params) (xs : List TaggedPoint) :
    (segments xs).map (projectEdge t) = edges (xs.map (TaggedPoint.eval t)) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rw [segments,List.map_cons,ih]
    cases xs <;> rfl

def InPool (U : Finset Point) (e : Segment) :=
  e.1 ∈ activePool U ∧ e.2 ∈ activePool U

theorem segments_pool {U : Finset Point} {xs : List TaggedPoint}
    (h : ∀ p ∈ xs, p ∈ activePool U) : ∀ e ∈ segments xs, InPool U e := by
  induction xs with
  | nil => simp [segments]
  | cons x xs ih =>
    intro e m
    rw [segments] at m
    rcases List.mem_cons.mp m with rfl|m
    · refine ⟨h _ List.mem_cons_self,h _ ?_⟩
      cases xs <;> simp
    exact ih (fun _ h' => h _ (.tail _ h')) _ m

def Corresponds (t : Params) (e : Event) (g : Gate) :=
  e.1.denominatorsNeZero t ∧ e.1.evalX t = g.point.1 ∧ e.2 = g.opens

theorem signs {o : Ordering} {x : ℝ} (h : DCH.Perturb.HasSign o x) :
    (o = .lt ↔ x < 0) ∧ (o = .gt ↔ 0 < x) := by
  cases o <;> simp [DCH.Perturb.HasSign] at h ⊢ <;> constructor <;> linarith

variable {U : Finset Point} {t : Params} {S T : Finset Point} {a b : Segment}

theorem rises_iff (h : Tests U t) (ha : InPool U a) (hb : InPool U b) :
    rises a b = true ↔ Rising (a.1.eval t) (a.2.eval t) (b.1.eval t) (b.2.eval t) := by
  simp only [rises,Bool.and_eq_true,beq_iff_eq,turn,
    (signs (h.turn _ hb.1 _ hb.2 _ ha.1)).2,(signs (h.turn _ hb.1 _ hb.2 _ ha.2)).1,
    (signs (h.turn _ ha.1 _ ha.2 _ hb.1)).1,(signs (h.turn _ ha.1 _ ha.2 _ hb.2)).2,
    Rising,and_assoc]

theorem crossing_spec (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (h : Tests U t) (ha : InPool U a) (hb : InPool U b)
    (ma : projectEdge t a ∈ edges (UpperChain S)) (mb : projectEdge t b ∈ edges (UpperChain T)) :
    List.Forall₂ (Corresponds t) (crossing a b).toList
      ((contactRecord (projectEdge t a,projectEdge t b)).toList.map Gate.finite) := by
  have iff : (rises a b || rises b a) = true ↔ ∃ c, intersect (projectEdge t a) (projectEdge t b) = some c := by
    rw [Bool.or_eq_true,rises_iff h ha hb,rises_iff h hb ha]
    exact crossing_iff gp dis ma mb
  unfold crossing contactRecord
  dsimp only
  cases hit : intersect (projectEdge t a) (projectEdge t b) with
  | none =>
    rw [ite_eq_right (fun z => by obtain ⟨c,e⟩ := iff.mp z;rw [hit] at e;contradiction)]
    exact .nil
  | some c =>
    rw [ite_eq_left (iff.mpr ⟨c,hit⟩)]
    obtain ⟨l,r,u,v,ne,eq⟩ := proper_meet gp dis ma mb hit
    have x := meetFormula _ _ (l.trans r) (u.trans v) ne
    refine .cons ⟨x.1,x.2.trans eq.symm,?_⟩ .nil
    change rises a b = decide (edgeSlope (projectEdge t a).l (projectEdge t a).r <
      edgeSlope (projectEdge t b).l (projectEdge t b).r)
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,rises_iff h ha hb]
    exact (rising_iff _ _ (l.trans r) (u.trans v)).trans (by simp [← eq,l,r,u,v])

def contacts : List Segment → List Segment → List Event
  | [], _ => []
  | _::_, [] => []
  | a::A,b::B => (crossing a b).toList ++
    if before a.2 b.2 then contacts A (b::B) else contacts (a::A) B
termination_by A B => A.length + B.length
decreasing_by all_goals simp

theorem appendRel {α β} {R : α → β → Prop} {a b c d}
    (h : List.Forall₂ R a b) (k : List.Forall₂ R c d) : List.Forall₂ R (a ++ c) (b ++ d) := by
  induction h with
  | nil => exact k
  | cons h _ ih => exact .cons h ih

theorem contacts_spec (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (h : Tests U t) (A B : List Segment)
    (ha : ∀ a ∈ A, InPool U a ∧ projectEdge t a ∈ edges (UpperChain S))
    (hb : ∀ b ∈ B, InPool U b ∧ projectEdge t b ∈ edges (UpperChain T)) :
    List.Forall₂ (Corresponds t) (contacts A B)
      (((sweep (A.map (projectEdge t)) (B.map (projectEdge t))).filterMap contactRecord).map Gate.finite) := by
  match A,B with
  | [],_ => simp [contacts,sweep]
  | _::_,[] => simp [contacts,sweep]
  | a::A,b::B =>
    obtain ⟨x,m⟩ := ha a List.mem_cons_self
    obtain ⟨y,n⟩ := hb b List.mem_cons_self
    have ord : before a.2 b.2 = true ↔ (projectEdge t a).r.1 ≤ (projectEdge t b).r.1 := by
      simp [before,projectEdge,(signs (h.x _ x.2 _ y.2)).2,sub_pos]
    rw [contacts,List.map_cons,List.map_cons,sweep]
    simp only [← ord]
    have front := crossing_spec gp dis h x y m n
    have eq : ∀ (p : Edge × Edge) (tail : List (Edge × Edge)), ((p::tail).filterMap contactRecord).map Gate.finite =
        (contactRecord p).toList.map Gate.finite ++ (tail.filterMap contactRecord).map Gate.finite := by
      intro p tail;cases z : contactRecord p <;> simp [z]
    rw [eq]
    apply appendRel front
    split
    · exact contacts_spec gp dis h A (b::B) (fun _ e => ha _ (.tail _ e)) hb
    exact contacts_spec gp dis h (a::A) B ha (fun _ e => hb _ (.tail _ e))
termination_by A.length+B.length
decreasing_by all_goals simp

theorem finite_spec (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (h : Tests U t) {A B : List TaggedPoint}
    (ha : ∀ a ∈ A, a ∈ activePool U) (hb : ∀ b ∈ B, b ∈ activePool U)
    (ea : A.map (TaggedPoint.eval t) = UpperChain S)
    (eb : B.map (TaggedPoint.eval t) = UpperChain T) :
    List.Forall₂ (Corresponds t) (contacts (segments A) (segments B))
      ((meetings (UpperChain S) (UpperChain T)).map Gate.finite) := by
  rw [meetings,← ea,← eb,← project_segments,← project_segments]
  exact contacts_spec gp dis h _ _
    (fun _ m => ⟨segments_pool ha _ m,by rw [← ea,← project_segments];exact List.mem_map_of_mem m⟩)
    (fun _ m => ⟨segments_pool hb _ m,by rw [← eb,← project_segments];exact List.mem_map_of_mem m⟩)

end DCH.Unified.Merger.MergerInit
