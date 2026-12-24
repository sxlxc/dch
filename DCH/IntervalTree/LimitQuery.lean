module

public import DCH.IntervalTree.ResidentDirectional
import Mathlib.Tactic

/-! Limit certificates for query trees whose distinct perturbed
separators can coincide in the original coordinates. Ancestors still
attain the envelope at every separator. Ties go to the right. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree
open Parametric Envelope Kinetic Set Cslib.Algorithms.Lean
open scoped Classical

def Dominates (S A : Finset Point) (x : ℝ) :=
  ∀ b ∈ S, ∃ a ∈ A, dual a x ≤ dual b x

theorem Dominates.transfer {S A : Finset Point} {x : ℝ} (d : Dominates S A x) {q : Point}
    (h : x ∈ activity A q) : x ∈ activity S q := by
  intro b hb; obtain ⟨a,ha,le⟩ := d b hb;exact (h a ha).trans le

def Index.Anchored (S A : Finset Point) : Index → Prop
  | .stop => True
  | .bucket B t => B⊆S ∧ t.Anchored S (A∪B)
  | .cut c l r => Dominates S A c ∧ l.Anchored S A ∧ r.Anchored S A

theorem Index.Anchored.path_subset {S A : Finset Point} {t : Index} (h : t.Anchored S A) (x : ℝ) :
    t.path x ⊆ S := by
  induction t generalizing A with
  | stop => exact Finset.empty_subset _
  | bucket B t ih => exact Finset.union_subset h.1 (ih h.2)
  | cut c l r il ir => by_cases k : x<c <;> simp only [Index.path,k,ite_true,ite_false]
                       · exact il h.2.1
                       · exact ir h.2.2

theorem Index.Anchored.decisions {S A : Finset Point} {t : Index} (h : t.Anchored S A)
    (sub : A⊆S) {q : Point} (feasible : (activity S q).Nonempty) {x : ℝ} (real : rightBound S q=↑x) :
    t.search q (rightBound A q)=rightBound (A∪t.path x) q := by
  induction t generalizing A with
  | stop => simp [search,path]
  | bucket B t ih =>
    simpa only [search,path,←rightBound_union,Finset.union_assoc] using ih h.2 (Finset.union_subset sub h.1)
  | cut c l r il ir =>
    have test := separator_comparison sub (c:=c) feasible (fun a => h.1.transfer a)
    rw [real,WithTop.coe_le_coe] at test
    by_cases lt : x<c
    · have branch : rightBound A q < ↑c := lt_of_not_ge (fun v => lt.not_ge (test.mp v))
      simp only [search,path,lt,branch,ite_true]; exact il h.2.1 sub
    · have branch : ¬rightBound A q < ↑c := (test.mpr (le_of_not_gt lt)).not_gt
      simp only [search,path,lt,branch,ite_false];exact ir h.2.2 sub

theorem Index.Anchored.lower_bound {S A : Finset Point} {t : Index} (h : t.Anchored S A)
    {q : Point} {b : WithTop ℝ} (le : rightBound S q ≤ b) : rightBound S q ≤ t.search q b := by
  induction t generalizing A b with
  | stop => exact le
  | bucket B t ih => exact ih h.2 (le_min le (rightBound_anti h.1 q))
  | cut c l r il ir => simp only [search];split
                       · exact il h.2.1 le
                       · exact ir h.2.2 le

structure LimitQuery (S : Finset Point) (t : Index) : Prop where
  anchored : t.Anchored S ∅
  path : ∀ x, Dominates S (t.path x) x

theorem LimitQuery.search {S t} (h : LimitQuery S t) {q : Point} (feasible : (activity S q).Nonempty) :
    t.search q ⊤=rightBound S q := by
  rcases eq_or_ne (rightBound S q) ⊤ with top|finite
  · exact le_antisymm (by rw [top]; exact le_top) (h.anchored.lower_bound le_top)
  obtain ⟨x,bound⟩ := WithTop.ne_top_iff_exists.mp finite
  have greatest := (rightBound_eq_iff feasible).mp bound.symm
  have route := h.anchored.decisions (Finset.empty_subset S) feasible bound.symm
  simp only [Finset.empty_union,show rightBound ∅ q=⊤ by simp [rightBound]] at route
  rw [route,bound.symm]
  have sub := h.anchored.path_subset x
  have onPath := activity_antitone sub q greatest.1
  apply (rightBound_eq_iff ⟨x,onPath⟩).mpr
  refine ⟨onPath,?_⟩
  intro y hy
  by_contra! hl
  obtain ⟨z,xz,stable⟩ := t.path_right x
  let u := min y z
  have xu : x<u := lt_min hl xz
  have hu := activity_between onPath hy xu.le (min_le_left y z)
  rw [←stable u ⟨xu.le,min_le_right ..⟩] at hu
  exact xu.not_ge (greatest.2 ((h.path u).transfer hu))

theorem LimitQuery.vertical {S t} (h : LimitQuery S t) {a : Option Point} {x : ℝ}
    (local_ : VerticalAnswer (t.path x) x a) : VerticalAnswer S x a := by
  cases a with
  | none =>
    apply Finset.eq_empty_iff_forall_notMem.mpr;intro b hb
    obtain ⟨p,mp,_⟩ := h.path x b hb
    rw [show t.path x=∅ from local_] at mp;contradiction
  | some p => exact ⟨h.anchored.path_subset x local_.1,(h.path x).transfer local_.2⟩

theorem LimitQuery.directional {S t} (h : LimitQuery S t) {a : Option Point} {x : ℝ}
    (local_ : DirectionalAnswer (t.path x) x a) : DirectionalAnswer S x a := by
  cases a with
  | none => exact h.vertical (a:=none) (x:=x) local_
  | some p =>
    refine ⟨h.anchored.path_subset x local_.1,(h.path x).transfer local_.2.1,?_⟩
    obtain ⟨y,xy,active⟩ := local_.2.2
    obtain ⟨z,xz,stable⟩ := t.path_right x
    have life := lt_min xy xz
    refine ⟨min y z,life,(h.path _).transfer ?_⟩
    rw [stable _ ⟨life.le,min_le_right ..⟩]
    exact activity_between local_.2.1 active life.le (min_le_left ..)

theorem Resident.contact_anchored {H D} {hp : Heap H D} {cap s t S A} (rep : Resident.Rep hp.toVerticalHeap cap s t)
    (h : t.Anchored S A) (q : Point) (feasible : (activity S q).Nonempty) (a : Option Point)
    (old : ∀ p, a=some p → p∈S ∧ p.1<q.1) :
    value q (s.contact hp.contact q a).ret=t.search q (value q a) ∧
      ∀ p,(s.contact hp.contact q a).ret=some p → p∈S ∧ p.1<q.1 := by
  induction rep generalizing a A with
  | stop => exact ⟨rfl,old⟩
  | @slot z B n s t hr cap _ ih =>
    have local_ := (hp.contact_ok hr q).1 (feasible.mono (activity_antitone h.1 q))
    have next := ih h.2 (choose q a (hp.contact z q).ret) (by
      intro p eq;unfold choose at eq;split at eq
      · exact old _ eq
      · have ⟨mem,lt⟩ := local_.2 p eq;exact ⟨h.1 mem,lt⟩)
    exact ⟨by simpa [Resident.contact,Index.search,local_.1] using next.1,next.2⟩
  | cut k _ _ il ir =>
    by_cases cmp : value q a<↑k
    · simpa [Resident.contact,Index.search,cmp] using il h.2.1 a old
    · simpa [Resident.contact,Index.search,cmp] using ir h.2.2 a old

theorem LimitQuery.contact {H D} {hp : Heap H D} {cap s t S} (h : LimitQuery S t) (rep : Resident.Rep hp.toVerticalHeap cap s t)
    (q : Point) (feasible : (activity S q).Nonempty) : BoundAnswer S q (s.contact hp.contact q none).ret :=
  let out := Resident.contact_anchored (hp:=hp) rep h.anchored q feasible none (by simp)
  ⟨out.1.trans (h.search feasible),out.2⟩

end DCH.IntervalTree
