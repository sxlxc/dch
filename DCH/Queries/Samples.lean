module

public import DCH.Queries.Public
import Mathlib.Tactic

/-! Tangent searches from eight fixed sample triples. Each chart supplies
an arbitrary-line result, then the two directional vertical reads at its
slope. A missing finite constraint can leave an arbitrary coordinate in
the source slot. The equality test still validates every public face. -/

@[expose] public section
noncomputable section
namespace DCH.Primal.Samples
open IntervalTree Kinetic Envelope Set Cslib.Algorithms.Lean
open scoped Classical

structure Row where
  source : Point
  low : Point
  high : Point

def query (q : Point) (k : Frame) (rev : Bool) := if rev then reflectSlope (k.apply q) else k.apply q

def slope (q : Point) (k : Frame) (rev : Bool) (a : Point) :=
  if rev then -edgeSlope a (query q k rev) else edgeSlope a (query q k rev)

def rowCandidate (q : Point) (k : Frame) (rev : Bool) (r : Row) : Option Candidate :=
  let t := slope q k rev r.source
  if dual (k.apply q) t = dual r.low t then some ⟨k,t,⟨r.low,reflectSlope r.high⟩⟩ else none

abbrev Table := Frame → Bool → Row

structure Row.Valid (q : Point) (k : Frame) (rev : Bool) (r : Row) (S : Finset Point) : Prop where
  source : ∃ a : Option Point, (∀ p, a=some p → p=r.source) ∧
    ((activity (chartSet S k rev) (query q k rev)).Nonempty → BoundAnswer (chartSet S k rev) (query q k rev) a)
  low : DirectionalAnswer (chartSet S k false) (slope q k rev r.source) (some r.low)
  high : DirectionalAnswer (chartSet S k true) (-(slope q k rev r.source)) (some r.high)

def indices := Frame.all.flatMap (fun k => [(k,false),(k,true)])

theorem mem_indices (k : Frame) (rev : Bool) : (k,rev) ∈ indices := by cases k <;> cases rev <;> decide

def all (q : Point) (table : Table) : List Candidate :=
  indices.filterMap fun (k,rev) => rowCandidate q k rev (table k rev)

private theorem directional_unique {S : Finset Point} {t : ℝ} {a b : Option Point}
    (ha : DirectionalAnswer S t a) (hb : DirectionalAnswer S t b) : a=b := by
  cases a with
  | none =>
    change S=∅ at ha
    subst S
    cases b with
    | none => rfl
    | some p => exact (Finset.notMem_empty p hb.1).elim
  | some p =>
    cases b with
    | none =>
      change S=∅ at hb
      subst S
      exact (Finset.notMem_empty p ha.1).elim
    | some q =>
      have eq := (ha.2.1 q hb.1).antisymm (hb.2.1 p ha.1)
      have x := (ha.2.leftmost hb.1 eq.symm).antisymm (hb.2.leftmost ha.1 eq)
      apply congrArg some
      exact Prod.ext x (by dsimp [dual] at eq; rw [x] at eq; linarith)

private def vertical (S : Finset Point) (t : ℝ) : Option Point :=
  if h : S.Nonempty then some (Classical.choice (rightAnswer_exists S h t)).line else none

private theorem vertical_ok (S : Finset Point) (t : ℝ) : DirectionalAnswer S t (vertical S t) := by
  by_cases h : S.Nonempty
  · exact (by simpa [vertical,h,DirectionalAnswer] using
      (show (Classical.choice (rightAnswer_exists S h t)).line ∈ S ∧ _ from
       ⟨(Classical.choice (rightAnswer_exists S h t)).stored,(Classical.choice (rightAnswer_exists S h t)).rightActive⟩))
  · simpa [vertical,h,DirectionalAnswer] using Finset.not_nonempty_iff_eq_empty.mp h

private def oracle {S q} {tab : Table} (valid : ∀ k r, (tab k r).Valid q k r S) : Oracles where
  vertical k r t := ⟨vertical (chartSet S k r) t,0⟩
  contact k r p := ⟨if p=query q k r then (valid k r).source.choose else (boundAnswer_exists (chartSet S k r) p).choose,0⟩

private theorem oracle_ok {S q} {tab : Table} (v : ∀ k r, (tab k r).Valid q k r S) : (oracle v).Valid S := by
  constructor
  · exact fun k r t => vertical_ok _ _
  · intro k r p feasible
    by_cases eq : p=query q k r
    · subst p; simpa [oracle] using (v k r).source.choose_spec.2 feasible
    · simpa [oracle,eq] using (boundAnswer_exists (chartSet S k r) p).choose_spec

private theorem exact_test {S q} {tab : Table} (v : ∀ k r, (tab k r).Valid q k r S) (k r) :
    let t := slope q k r (tab k r).source
    ((oracle v).test k (k.apply q) t).ret=rowCandidate q k r (tab k r) := by
  have l := directional_unique (vertical_ok ..) (v k r).low
  have h := directional_unique (vertical_ok ..) (v k r).high
  simp [Oracles.test,Oracles.face,upperFaceQuery,oracle,l,h,rowCandidate]

private theorem appears {S q} {tab : Table} (v : ∀ k r, (tab k r).Valid q k r S) (k : Frame) {t : ℝ}
    (mem : t ∈ ((oracle v).slopes k (k.apply q)).ret) : ∃ r, slope q k r (tab k r).source=t := by
  have h₁ := (v k false).source.choose_spec.1
  have h₂ := (v k true).source.choose_spec.1
  simp only [Oracles.slopes,oracle,query,Bool.false_eq_true,ite_false,ite_true,TimeM.ret_bind,
    TimeM.ret_pure,List.mem_append,Option.mem_toList] at mem
  rcases mem with l | r
  · obtain ⟨p,eq,et⟩ := Option.map_eq_some_iff.mp l
    exact ⟨false,by simpa [slope,query,←h₁ p eq] using et⟩
  · obtain ⟨p,eq,et⟩ := Option.map_eq_some_iff.mp r
    exact ⟨true,by simpa [slope,query,←h₂ p eq] using et⟩

theorem sound {S q} {tab : Table} (v : ∀ k r, (tab k r).Valid q k r S) {c : Candidate} (mem : c ∈ all q tab) :
    c.Valid S q := by
  obtain ⟨⟨k,r⟩,_,hit⟩ := List.mem_filterMap.mp mem
  let t := slope q k r (tab k r).source
  let o := oracle v
  have f := o.face_correct (oracle_ok v) k t
  have test : (o.test k (k.apply q) t).ret=some c := (exact_test v k r).trans hit
  cases eq : (o.face k t).ret with
  | none => simp [Oracles.test,eq] at test
  | some face =>
    by_cases h : dual (k.apply q) t=dual face.a t
    · obtain rfl : (⟨k,t,face⟩ : Candidate)=c := by simpa [Oracles.test,eq,h] using test
      exact ⟨by simpa [eq] using f,h⟩
    · simp [Oracles.test,eq,h] at test

theorem complete {S q} {tab : Table} (v : ∀ k r, (tab k r).Valid q k r S) : Complete (all q tab) S q := by
  intro a ha ne d side
  obtain ⟨c,hc,mem,orientation⟩ := Oracles.enumerate_complete (oracle_ok v) ha ne side
  obtain ⟨k,_,t,ts,hit⟩ := (Oracles.enumerate_spec (oracle v) q Frame.all c).mp hc
  obtain ⟨r,eq⟩ := appears v k ts
  refine ⟨c,List.mem_filterMap.mpr ⟨(k,r),mem_indices ..,?_⟩,mem,orientation⟩
  rw [←eq] at hit
  exact (exact_test v k r).symm.trans hit

end DCH.Primal.Samples
