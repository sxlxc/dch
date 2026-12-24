module

public import DCH.Merger.EventLinks
import Mathlib.Tactic

/-! Sort the four possible vertical-side records into the already sorted finite
overlay, then orient each physical sweep by its half-open incidence rule. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.EventLinks
open Overlay PointerMachine FingerTree.Code FingerTree.Code.Flow

def Before (a b : Tagged) := a.point.1 ≤ b.point.1

theorem finite_order {S T : Finset Point} :
    (finiteEvents (UpperChain S) (UpperChain T)).Pairwise Before := by
  apply List.pairwise_map.mpr
  exact (meetings_ordered (upperChain_increasing S) (upperChain_increasing T)).imp_of_mem
    fun h _ before => ((intersect_bounds (record_info h).2.2).2.1).trans before

def insertEvent (e : Tagged) : List Tagged → List Tagged × ℕ
  | [] => ([e],1)
  | x::xs =>
    if e.point.1 ≤ x.point.1 then (e::x::xs,1)
    else let (ys,t) := insertEvent e xs; (x::ys,t+1)

theorem insertEvent_spec (e : Tagged) (xs : List Tagged) :
    (insertEvent e xs).1.Perm (e::xs) ∧ (insertEvent e xs).2 ≤ xs.length+1 ∧
    (xs.Pairwise Before → (insertEvent e xs).1.Pairwise Before) := by
  induction xs with
  | nil => simp [insertEvent]
  | cons x xs ih =>
    rcases ih with ⟨perm,time,ordered⟩
    by_cases h : e.point.1 ≤ x.point.1
    · simp only [insertEvent,ite_eq_left h]
      refine ⟨.refl _,by simp,fun sorted => List.pairwise_cons.mpr ⟨?_,sorted⟩⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|mem
      · exact h
      · exact h.trans ((List.pairwise_cons.mp sorted).1 y mem)
    · simp only [insertEvent,ite_eq_right h,List.length_cons]
      refine ⟨(List.Perm.cons x perm).trans (.swap _ _ _),by omega,fun sorted => List.pairwise_cons.mpr ⟨?_,ordered (List.pairwise_cons.mp sorted).2⟩⟩
      intro y hy
      rcases List.mem_cons.mp (perm.mem_iff.mp hy) with rfl|mem
      · exact (le_of_not_ge h : x.point.1 ≤ _)
      · exact (List.pairwise_cons.mp sorted).1 y mem

def addSides (xs : List Tagged) : List Tagged → List Tagged × ℕ
  | [] => (xs,0)
  | e::rest =>
    let (ys,t) := insertEvent e xs
    let (zs,u) := addSides ys rest
    (zs,t+u)

theorem addSides_spec (xs es : List Tagged) :
    (addSides xs es).1.Perm (es++xs) ∧ (addSides xs es).2 ≤ es.length*(xs.length+es.length) ∧
    (xs.Pairwise Before → (addSides xs es).1.Pairwise Before) := by
  induction es generalizing xs with
  | nil => simp [addSides]
  | cons e es ih =>
    obtain ⟨p,t,o⟩ := insertEvent_spec e xs
    obtain ⟨q,u,s⟩ := ih (insertEvent e xs).1
    have len := p.length_eq
    simp only [addSides,List.length_cons]
    refine ⟨q.trans ((List.Perm.append_left es p).trans ?_),?_,s ∘ o⟩
    · exact List.perm_middle
    · simp only [List.length_cons] at len
      rw [len,show xs.length+1+es.length=xs.length+(es.length+1) by omega] at u
      rw [Nat.add_mul,one_mul]
      omega

def sortedEvents (A B : List Point) := addSides (finiteEvents A B) (sideEvents A B)

theorem sortedEvents_spec {S T : Finset Point} (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T) :
    let events := sortedEvents (UpperChain S) (UpperChain T)
    events.1.Pairwise Before ∧ (∀ z, z ∈ events.1 ↔ z.Genuine S T) ∧
    events.2 ≤ 4*((UpperChain S).length+(UpperChain T).length+4) := by
  obtain ⟨p,t,o⟩ := addSides_spec (finiteEvents (UpperChain S) (UpperChain T)) (sideEvents (UpperChain S) (UpperChain T))
  have small : (sideEvents (UpperChain S) (UpperChain T)).length ≤ 4 := List.length_filterMap_le ..
  have visits := meetings_linear (UpperChain S) (UpperChain T)
  refine ⟨o finite_order,fun z => ?_,?_⟩
  · rw [genuine_iff_emitted gp dis]
    simpa only [sortedEvents,List.mem_append,or_comm] using p.mem_iff (a:=z)
  · apply t.trans
    apply Nat.mul_le_mul small
    simp only [finiteEvents,List.length_map]
    omega

def direction (A B : List Point) (rev : Bool) : List Tagged :=
  let xs := (sortedEvents A B).1.filter (fun z => mirrored z.tag == rev)
  if rev then xs.reverse else xs

theorem direction_spec {S T : Finset Point} (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T) (rev : Bool) :
    let stream := direction (UpperChain S) (UpperChain T) rev
    (∀ z, z ∈ stream ↔ z.Genuine S T ∧ mirrored z.tag=rev) ∧
    stream.Pairwise (fun a b => coord rev a.point.1 ≤ coord rev b.point.1) := by
  obtain ⟨ord,mem,_⟩ := sortedEvents_spec gp dis
  have filtered := List.Pairwise.filter (fun z => mirrored z.tag == rev) ord
  cases rev <;> simp only [direction,Bool.false_eq_true,ite_false,ite_true,List.mem_reverse,
    List.mem_filter,beq_iff_eq,mem,coord]
  · exact ⟨fun _ => trivial,filtered⟩
  · exact ⟨fun _ => trivial,List.pairwise_reverse.mpr (filtered.imp (fun h => neg_le_neg h))⟩

theorem initialize_geometry {S T : Finset Point} (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (rev : Bool) (loc : Point → ℕ) (addr : Tagged → ℕ)
    (m : Memory) (un : ((direction (UpperChain S) (UpperChain T) rev).map addr).Nodup)
    (input : Incidence.Stream m.heap ((direction (UpperChain S) (UpperChain T) rev).map (tagCell addr rev)))
    (vertices : Incidence.Stream m.heap (cells loc rev (UpperChain (S∪T))))
    (p : m.regs 0=Incidence.head ((direction (UpperChain S) (UpperChain T) rev).map (tagCell addr rev))) (v : m.regs 1=Incidence.head (cells loc rev (UpperChain (S∪T))))
    (prev : m.regs 2=.nil) (zero : m.regs 3=.nil) :
    ∃ n : Memory, ∃ call : (machine Incidence.blocks).Call (Incidence.At 0 m) (Incidence.At 5 n),
      call.time ≤ 9*((direction (UpperChain S) (UpperChain T) rev).length+(UpperChain (S∪T)).length)+1 ∧ call.space ≤ m.heap.keys.card ∧
      n.heap.keys=m.heap.keys ∧ ∀ z ∈ (direction (UpperChain S) (UpperChain T) rev), ∃ l r,
        Adjacent (upperVertices (S ∪ T : Finset Point)) l r ∧ Mixed S T l r ∧ z.tag.InSpan l r z.point.1 ∧
        Incidence.Written n.heap (addr z,if rev then (.ptr (loc r),.ptr (loc l)) else (.ptr (loc l),.ptr (loc r))) := by
  obtain ⟨mem,order⟩ := direction_spec gp dis rev
  exact initialize_partners gp dis rev _ loc addr (fun z hz => (mem z).mp hz) order m un input vertices p v prev zero

end DCH.Merger.EventLinks
