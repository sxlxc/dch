module

public import DCH.Unified.Merger.MergerInit.Ray
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

namespace Ray

structure Slider where
  back : List TaggedPoint
  front : List TaggedPoint

def start (xs : List TaggedPoint) : Slider := ⟨[],xs⟩
def Slider.all (c : Slider) := c.back.reverse ++ c.front
def seek (test : TaggedPoint → Bool) (c : Slider) : Slider :=
  let r := MarkerGap.readWhile test c.front
  ⟨r.taken.reverse ++ c.back,r.rest⟩

structure Ready (t : Params) (T : Finset Point) (c : Slider) (d : Bool) (x : ℝ) : Prop where
  chain : c.all.map (TaggedPoint.eval t) = UpperChain T
  past : ∀ q ∈ c.back, earlier d (q.eval t).1 x

structure Located (t : Params) (T : Finset Point) (c : Slider) (d : Bool) (x : ℝ) : Prop
    extends Ready t T c d x where
  future : ∀ q ∈ c.front, ¬earlier d (q.eval t).1 x

variable {t : Params} {T : Finset Point} {c : Slider} {d : Bool} {x y : ℝ}

theorem Ready.mono (a : Ready t T c d x) (h : x ≤ y) : Ready t T c d y := by
  refine ⟨a.chain,?_⟩
  intro q m
  have e := a.past q m
  cases d
  · exact lt_of_lt_of_le e h
  exact le_trans e h

theorem seek_all (test : TaggedPoint → Bool) (c : Slider) : (seek test c).all = c.all := by
  have eq (xs : List TaggedPoint) :
      (MarkerGap.readWhile test xs).taken ++ (MarkerGap.readWhile test xs).rest = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => cases h : test x <;> simp [MarkerGap.readWhile,h,ih]
  simp [Slider.all,seek,eq]

theorem seek_located (a : Ready t T c d x) (test : TaggedPoint → Bool)
    (correct : ∀ q ∈ c.front, test q = true ↔ earlier d (q.eval t).1 x) :
    Located t T (seek test c) d x := by
  have sort : c.all.Pairwise (fun p q => (p.eval t).1 < (q.eval t).1) :=
    (List.pairwise_map (f:=TaggedPoint.eval t)).mp (show (c.all.map (TaggedPoint.eval t)).Pairwise (fun p q => p.1 < q.1) by
      rw [a.chain];exact upperChain_increasing T)
  have inner := (List.pairwise_append.mp sort).2.1
  have proof (xs : List TaggedPoint) (ord : xs.Pairwise (fun p q => (p.eval t).1 < (q.eval t).1))
      (h : ∀ q ∈ xs, test q = true ↔ earlier d (q.eval t).1 x) :
      (∀ q ∈ (MarkerGap.readWhile test xs).taken, earlier d (q.eval t).1 x) ∧
      (∀ q ∈ (MarkerGap.readWhile test xs).rest, ¬earlier d (q.eval t).1 x) := by
    induction xs with
    | nil => simp [MarkerGap.readWhile]
    | cons q qs ih =>
      have e := h _ List.mem_cons_self
      obtain ⟨l,r⟩ := List.pairwise_cons.mp ord
      cases b : test q with
      | true =>
        obtain ⟨i,j⟩ := ih r (fun _ m => h _ (.tail _ m))
        simpa [MarkerGap.readWhile,b] using And.intro (And.intro (e.mp b) i) j
      | false =>
        have ne : ¬ earlier d (q.eval t).1 x := by simp [← e,b]
        simp only [MarkerGap.readWhile,b,Bool.false_eq_true,↓reduceIte,List.not_mem_nil,
          false_implies,implies_true,true_and,List.forall_mem_cons]
        refine ⟨ne,?_⟩
        intro p m
        have lt := l p m
        cases d <;> simp [earlier] at ne ⊢ <;> linarith
  obtain ⟨l,r⟩ := proof c.front inner correct
  refine ⟨⟨by rw [seek_all];exact a.chain,?_⟩,r⟩
  intro q m
  rcases List.mem_append.mp m with m|m
  · exact l _ (List.mem_reverse.mp m)
  exact a.past _ m

theorem edge_in (xs ys : List Point) (a b : Point) :
    (⟨a,b⟩ : Edge) ∈ edges (xs ++ a::b::ys) := by
  induction xs with
  | nil => exact List.mem_cons_self
  | cons x xs ih =>
    cases xs <;> exact .tail _ ih

theorem Ready.edge {a b : TaggedPoint} {xs ys : List TaggedPoint}
    (r : Ready t T ⟨a::xs,b::ys⟩ d x) :
    (⟨a.eval t,b.eval t⟩ : Edge) ∈ edges (UpperChain T) ∧ (a.eval t).1 < (b.eval t).1 := by
  have eq := r.chain
  simp only [Slider.all,List.reverse_cons,List.append_assoc,List.singleton_append,List.map_append,
    List.map_cons] at eq
  have sorted := upperChain_increasing T
  rw [← eq] at sorted ⊢
  exact ⟨edge_in ..,(List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1 _ List.mem_cons_self⟩

theorem Ready.vertex (a : Ready t T c d x) {q} (m : q ∈ c.all) : q.eval t ∈ UpperChain T := by
  rw [← a.chain];exact List.mem_map_of_mem m

end Ray
end DCH.Unified.Merger.MergerInit
