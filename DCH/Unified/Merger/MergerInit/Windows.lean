module

public import DCH.Unified.Merger.MergerInit.Gates
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

/-- Adjacent gate pairs in left-to-right order. On the padded chains
the gate columns are strictly increasing, so only polarity is tested. -/
def windows (es : List Event) : List SymGap :=
  ((neighbors es).filter fun z => z.1.2).map fun z => ⟨z.1.1,z.2.1⟩

theorem windows_length (es : List Event) : (windows es).length ≤ es.length := by
  rw [windows,List.length_map]
  exact (List.length_filter_le ..).trans (neighbors_length _)

def Span (t : Params) (g : SymGap) (b : ColumnBand) :=
  g.denominatorsNeZero t ∧ g.eval t = b

theorem window_spec {t : Params} {es : List Event} {gs : List Gate}
    (pairs : List.Forall₂ (Corresponds t) es gs)
    (ord : gs.Pairwise (fun x y => x.point.1 < y.point.1)) :
    List.Forall₂ (Span t) (windows es)
      (((neighbors gs).filter (fun (a,b) => decide (a.point.1 < b.point.1) && a.opens)).map
        (fun (a,b) => (a.point.1,b.point.1))) := by
  induction pairs with
  | nil => exact .nil
  | @cons e g es gs p pairs ih =>
    have tail := ih (List.pairwise_cons.mp ord).2
    cases pairs with
    | nil => exact .nil
    | @cons x y xs ys q _ =>
      have lt := (List.pairwise_cons.mp ord).1 y List.mem_cons_self
      unfold windows at tail ⊢
      simp only [neighbors]
      simp only [List.filter_cons,lt,decide_true,Bool.true_and,p.2.2]
      split
      · exact .cons ⟨⟨p.1,q.1⟩,Prod.ext p.2.1 q.2.1⟩ tail
      exact tail

theorem GateSpec.windows {t : Params} {A B : List Point} {es : List Event}
    (a : GateSpec t A B es) : List.Forall₂ (Span t) (windows es) (realBands A B) :=
  window_spec a.1 a.2

theorem windows_snoc (es : List Event) (x y : Event) :
    windows (es ++ [x,y]) =
      windows (es ++ [x]) ++ (if x.2 then [⟨x.1,y.1⟩] else []) := by
  have adj : neighbors (es ++ [x,y]) = neighbors (es ++ [x]) ++ [(x,y)] := by
    induction es with
    | nil => rfl
    | cons z es ih =>
      cases es with
      | nil => rfl
      | cons w ws =>
        simp only [List.cons_append,neighbors] at ih ⊢
        rw [ih]
  simp only [windows,adj,List.filter_append,List.map_append]
  cases e : x.2 <;> simp [e]

theorem events_length (I : Inputs) (d : Bool) :
    (events I d).length ≤ I.left.length+I.right.length+8 := by
  have len (A B : List Segment) : (contacts A B).length ≤ A.length+B.length := by
    induction A,B using contacts.induct with
    | case1 => simp [contacts]
    | case2 => simp [contacts]
    | case3 a A b B l r =>
      rw [contacts,List.length_append]
      have le : (crossing a b).toList.length ≤ 1 := by cases crossing a b <;> simp
      simp only [List.length_cons] at l r ⊢
      split <;> omega
  apply (len _ _).trans
  rw [Machine.segments_length,Machine.segments_length]
  cases d <;> simp [source,west,east,wrap] <;> omega

theorem windows_pool {I : Inputs} {d : Bool} :
    ∀ g ∈ windows (events I d), ∀ p ∈ g.points, p ∈ activePool I.points := by
  have pool' (A B : List Segment) (a : ∀ e ∈ A, InPool I.points e)
      (b : ∀ e ∈ B, InPool I.points e) :
      ∀ z ∈ contacts A B, ∀ p ∈ z.1.points, p ∈ activePool I.points := by
    induction A,B using contacts.induct with
    | case1 => simp [contacts]
    | case2 => simp [contacts]
    | case3 x xs y ys ih jh =>
      intro z m p hp
      rw [contacts] at m
      rcases List.mem_append.mp m with m|m
      · unfold crossing at m
        split at m
        · simp only [Option.toList_some,List.mem_singleton] at m
          subst z
          have ⟨l,r⟩ := a x List.mem_cons_self
          have ⟨u,v⟩ := b y List.mem_cons_self
          simp only [SymX.points,List.mem_cons,List.not_mem_nil,or_false] at hp
          rcases hp with rfl|rfl|rfl|rfl <;> assumption
        contradiction
      split at m
      · exact ih (fun _ m => a _ (.tail _ m)) b z m p hp
      exact jh a (fun _ m => b _ (.tail _ m)) z m p hp
  have ok := pool' _ _ (segments_pool (source_pool I d)) (segments_pool (source_pool I (!d)))
  intro g m p hp
  obtain ⟨⟨x,y⟩,mem,rfl⟩ := List.mem_map.mp m
  obtain ⟨l,r,eq⟩ := neighbors_split (List.mem_filter.mp mem).1
  change events I d = _ at eq
  rcases List.mem_append.mp hp with h|h
  · exact ok x (show x ∈ events I d by rw [eq];simp) p h
  exact ok y (show y ∈ events I d by rw [eq];simp) p h
end DCH.Unified.Merger.MergerInit
