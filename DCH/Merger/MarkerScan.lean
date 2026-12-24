module

public import DCH.Merger.ClippedVertices
import Mathlib.Tactic

/-! # A linear joint scan for newly created marker shortcuts

A forward cursor discards points up to the left marker and takes vertices
strictly before the right marker. Its unconsumed suffix feeds the next gap.
-/

@[expose] public section
noncomputable section
namespace DCH.MarkerGap
open Set
open scoped Classical

structure Prefix (α : Type*) where
  taken : List α
  rest : List α
  visits : ℕ

def readWhile {α : Type*} (test : α → Bool) : List α → Prefix α
  | [] => ⟨[],[],1⟩
  | p :: L => if test p then
      let r := readWhile test L
      ⟨p :: r.taken,r.rest,r.visits+1⟩
    else ⟨[],p::L,1⟩

theorem readWhile_cost {α : Type*} (test : α → Bool) (L : List α) :
    (readWhile test L).taken.length+(readWhile test L).rest.length = L.length ∧
    (readWhile test L).visits = (readWhile test L).taken.length+1 := by
  induction L with
  | nil => simp [readWhile]
  | cons p L ih =>
    cases h : test p <;> simp [readWhile,h]
    omega

theorem readWhile_spec {α : Type*} {R : α → α → Prop} (test : α → Bool) (L : List α)
    (sorted : L.Pairwise R) (down : ∀ a b : α, R a b → test b → test a) :
    (readWhile test L).taken = L.filter test ∧
      (readWhile test L).rest = L.filter (fun p => !test p) := by
  induction L with
  | nil => simp [readWhile]
  | cons p L ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp sorted
    obtain ⟨a,b⟩ := ih tail
    cases e : test p with
    | true => simp [readWhile,e,a,b]
    | false =>
      have no (q : α) (hq : q ∈ L) : test q = false :=
        Bool.eq_false_iff.mpr fun yes => by simpa [e] using down p q (first q hq) yes
      have rem : L.filter (fun x => ! test x) = L := List.filter_eq_self.mpr (fun q hq => by simp [no q hq])
      have skip : L.filter test = [] := List.filter_eq_nil_iff.mpr (fun q hq => by simp [no q hq])
      simp [readWhile,e,rem,skip]

/-- Each gap is given by the two real abscissae of its ray or equality markers. -/
def scan : List (ℝ × ℝ) → List Point → List Shortcut × ℕ
  | [], _ => ([],0)
  | (l,r)::G,V =>
    let pre := readWhile (fun (p : Point) => decide (p.1 ≤ l)) V
    let run := readWhile (fun (p : Point) => decide (p.1 < r)) pre.rest
    let (tail,cost) := scan G run.rest
    ((cutRun run.taken).toList ++ tail,cost+pre.visits+run.visits+run.taken.length+1)

theorem scan_linear (G : List (ℝ × ℝ)) (V : List Point) :
    (scan G V).2 ≤ 2*V.length+3*G.length := by
  induction G generalizing V with
  | nil => simp [scan]
  | cons m G ih =>
    rcases m with ⟨l,r⟩
    let pre := readWhile (fun (p : Point) => decide (p.1 ≤ l)) V
    let run := readWhile (fun (p : Point) => decide (p.1 < r)) pre.rest
    have ha : pre.taken.length+pre.rest.length=V.length ∧ pre.visits=pre.taken.length+1 :=
      readWhile_cost _ _
    have hb : run.taken.length+run.rest.length=pre.rest.length ∧ run.visits=run.taken.length+1 :=
      readWhile_cost _ _
    have hc := ih run.rest
    change (scan G run.rest).2+pre.visits+run.visits+run.taken.length+1 ≤ 2*V.length+3*(G.length+1)
    omega

def band (m : ℝ × ℝ) (p : Point) := decide (m.1 < p.1 ∧ p.1 < m.2)

theorem scan_eq (G : List (ℝ × ℝ)) (V : List Point)
    (order : G.Pairwise (fun m n => m.2 ≤ n.1))
    (width : ∀ m ∈ G, m.1 ≤ m.2) (vert : V.Pairwise (fun a b => a.1 < b.1)) :
    (scan G V).1 = G.filterMap (fun m => cutRun (V.filter (band m))) := by
  induction G generalizing V with
  | nil => rfl
  | cons m G ih =>
    rcases m with ⟨l,r⟩
    let pre := readWhile (fun (p : Point) => decide (p.1 ≤ l)) V
    let run := readWhile (fun (p : Point) => decide (p.1 < r)) pre.rest
    have hp : pre.rest = V.filter (fun p => !decide (p.1 ≤ l)) :=
      (readWhile_spec _ V vert (by simp; grind)).2
    have sorted : pre.rest.Pairwise (fun a b => a.1 < b.1) := hp ▸ vert.filter _
    have hr := readWhile_spec (fun p : Point => decide (p.1 < r)) pre.rest sorted (by simp; grind)
    change run.taken = _ ∧ run.rest = _ at hr
    have splitRun : run.taken = V.filter (band (l,r)) := by
      rw [hr.1,hp,List.filter_filter]
      apply List.filter_congr
      intro p _
      by_cases h : p.1 ≤ l <;> simp_all [band]
    have tail (n : ℝ × ℝ) (hn : n ∈ G) :
        run.rest.filter (band n) = V.filter (band n) := by
      rw [hr.2,hp,List.filter_filter,List.filter_filter]
      apply List.filter_congr
      intro p _
      have lr : l ≤ r := width (l,r) (by simp)
      have rn : r ≤ n.1 := (List.pairwise_cons.mp order).1 _ hn
      simp [band]
      grind
    have ih' := ih run.rest (List.pairwise_cons.mp order).2 (fun n hn => width n (by simp [hn]))
      (hr.2 ▸ sorted.filter _)
    have restore : G.filterMap (fun n => cutRun (run.rest.filter (band n))) =
        G.filterMap (fun n => cutRun (V.filter (band n))) :=
      List.filterMap_congr (fun n hn => congrArg cutRun (tail n hn))
    change (cutRun run.taken).toList ++ (scan G run.rest).1 = _
    rw [splitRun,ih',restore]
    cases h : cutRun (V.filter (band (l,r))) <;> simp [h]

/-- The forward scan emits exactly the certified family from the canonical
outer-vertex list. Each list element and each marker pair pays constant work. -/
theorem scan_correct {S T : Finset Point} {H : Finset Shortcut} (G : List (MarkerGap S T H))
    (order : G.Pairwise (fun m n => m.hi.1 ≤ n.lo.1))
    (width : ∀ m ∈ G, m.lo.1 ≤ m.hi.1) :
    let result := scan (G.map fun m => (m.lo.1,m.hi.1)) (UpperChain T)
    result.1.toFinset = family G.toFinset ∧ result.2 ≤ 2*(UpperChain T).length+3*G.length := by
  let A := G.map (fun m => (m.lo.1,m.hi.1))
  have ord : A.Pairwise (fun m n => m.2 ≤ n.1) := List.pairwise_map.mpr order
  have wd (m : ℝ × ℝ) (hm : m ∈ A) : m.1 ≤ m.2 := by
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hm
    exact width g hg
  have output := scan_eq A (UpperChain T) ord wd (upperChain_increasing T)
  have same (m : MarkerGap S T H) : cutRun ((UpperChain T).filter (band (m.lo.1,m.hi.1))) = m.newCut := by
    unfold newCut vertices
    congr 1
    apply List.filter_congr
    intro p _
    simp [band,slab]
  constructor
  · ext k
    simp only [output,List.mem_toFinset,List.mem_filterMap,List.mem_map,family_mem,A]
    constructor
    · rintro ⟨_,⟨m,hm,rfl⟩,eq⟩
      exact ⟨m,hm,(same m).symm.trans eq⟩
    · rintro ⟨m,hm,eq⟩
      exact ⟨_,⟨m,hm,rfl⟩,(same m).trans eq⟩
  · simpa [A] using scan_linear A (UpperChain T)

end DCH.MarkerGap
