module

public import DCH.Unified.Merger.MergerInit.Dispose
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

structure Marker where
  origin : SymX
  left : SymX
  right : SymX

def Marker.exits (m : Marker) : Gaps.Exit := (m.left,m.right)

def Eligible (U : Finset Point) (t : Params) (x : SymX) :=
  (∀ p ∈ x.points, p ∈ activePool U) ∧ x.denominatorsNeZero t

def Accurate (U : Finset Point) (t : Params) :=
  ∀ x y, Eligible U t x → Eligible U t y →
    symLtX x y = decide (x.evalX t < y.evalX t)

theorem accurate (U : Finset Point) : ∀ᶠ t in levels, Accurate U t := by
  filter_upwards [symLtX_agrees U] with t h
  exact fun x y a b => h x y (by cases x <;> exact a.1) (by cases y <;> exact b.1) a.2 b.2

structure Agrees (U : Finset Point) (t : Params) (m : Marker) (v : Selected) : Prop where
  origin : Eligible U t m.origin
  left : Eligible U t m.left
  right : Eligible U t m.right
  atOrigin : m.origin.evalX t = v.origin.1
  atLeft : m.left.evalX t = v.left.1
  atRight : m.right.evalX t = v.right.1
  vertex : ∃ p, m.origin = .point p ∧ p.eval t = v.origin

def accept (prev : Option SymX) (m : Marker) :=
  match prev with
  | none => true
  | some p => symLtX p m.left

def greedy (prev : Option SymX) : List Marker → List Marker
  | [] => []
  | m::ms => if accept prev m then m::greedy (some m.right) ms else greedy prev ms

theorem greedy_sub (p : Option SymX) (ms : List Marker) : (greedy p ms).Sublist ms := by
  induction ms generalizing p with
  | nil => exact .slnil
  | cons m ms ih =>
    rw [greedy]
    split
    · exact .cons_cons _ (ih _)
    exact .cons _ (ih _)

variable {U : Finset Point} {t : Params} {ms : List Marker} {vs : List Selected}

theorem greedy_tail (cmp : Accurate U t) (rows : List.Forall₂ (Agrees U t) ms vs)
    {m : Marker} {v : Selected} (e : Agrees U t m v) :
    List.Forall₂ (Agrees U t) (greedy (some m.right) ms) (selectTail v vs) := by
  induction rows generalizing m v with
  | nil => exact .nil
  | @cons a b xs ys h _ ih =>
    simp only [greedy,accept,selectTail,cmp _ _ e.right h.left,e.atRight,h.atLeft,decide_eq_true_eq]
    split
    · exact .cons h (ih h)
    exact ih e

theorem greedy_spec (cmp : Accurate U t) (rows : List.Forall₂ (Agrees U t) ms vs) :
    List.Forall₂ (Agrees U t) (greedy none ms) (selectRecords vs) := by
  cases rows with
  | nil => exact .nil
  | cons a r => exact .cons a (greedy_tail cmp r a)

def candidates (A B : List Point) :=
  (PointCertificate.candidates A.toFinset B.toFinset ∅).map Selected.ofCertificate

theorem selected_eq {A B : List Point} (leg : (Inputs.mk A B).Legal) :
    (initializeSelected A B).1 = some (selectRecords (candidates A B)) := by
  let cs := PointCertificate.candidates A.toFinset B.toFinset ∅
  have sorted : A.Pairwise (fun p q => p.1 < q.1) := (show A = UpperChain A.toFinset from leg.1) ▸ upperChain_increasing A.toFinset
  have hi := candidatesInside_spec A B.toFinset (sorted.imp (fun h => h.le))
  have outer : B = UpperChain B.toFinset := leg.2
  have inner : A = UpperChain A.toFinset := leg.1
  rw [← outer] at hi
  have pts : (candidatesInside A B).1 = cs.map (fun c => c.origin) := by
    rw [hi.1]
    change _ = ((UpperChain A.toFinset).filterMap _).map _
    rw [← inner]
    apply (origin_filter_aux A _).symm
    intro p hp
    exact mem_upperChain.mp (inner ▸ hp)
  have l : (initializeExits A B false).1 = some (cs.map (fun c => c.left)) :=
    (initializeExits_correct leg false).1
  have r : (initializeExits A B true).1 = some (cs.map (fun c => c.right)) :=
    (initializeExits_correct leg true).1
  have packed (cs : List (PointCertificate A.toFinset B.toFinset ∅)) : pack (cs.map (fun c => c.origin)) (cs.map (fun c => c.left))
      (cs.map (fun c => c.right)) = cs.map Selected.ofCertificate := by
    induction cs with
    | nil => rfl
    | cons c cs ih => simp [pack,ih,Selected.ofCertificate]
  simp [initializeSelected,pts,l,r,packed,candidates,cs]

theorem greedy_initial {A B : List Point} (leg : (Inputs.mk A B).Legal)
    (cmp : Accurate U t) (rows : List.Forall₂ (Agrees U t) ms (candidates A B)) :
    ∃ V, (initializeSelected A B).1 = some V ∧
      List.Forall₂ (Agrees U t) (greedy none ms) V ∧
      V.Pairwise (fun p q => p.origin.1 < q.origin.1) ∧ V.length ≤ A.length := by
  obtain ⟨L,_,h,_,sorted,len⟩ := initializeSelected_full leg
  refine ⟨_,h,?_,List.pairwise_map.mpr sorted,by simpa using len⟩
  rw [selected_eq leg,Option.some.injEq] at h
  rw [← h]
  exact greedy_spec cmp rows

end DCH.Unified.Merger.MergerInit
