module

public import DCH.IntervalTree.LimitQuery
public import DCH.Perturb.Online
public import DCH.Perturb.Endpoints
import all DCH.IntervalTree.Search
import Mathlib.Tactic

/-! Recover the query invariant from a single symbolic tree with
convergent separators and exact, finite original point buckets. This
allows coincident limiting separator coordinates at arbitrary depths. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree
open Envelope Perturb Filter Set
open scoped Topology Classical

theorem Index.anchored_of_ordered {S A : Finset Point} {D : Set ℝ} (t : Index)
    (h : t.Ordered S D) (cov : S.Nonempty → t.Covers S A D) : t.Anchored S A := by
  induction t generalizing A D with
  | stop => trivial
  | bucket B t ih => exact ⟨h.1,ih h.2 fun m => cover_bucket (cov m)⟩
  | cut c l r il ir =>
    refine ⟨fun b hb => ?_,il h.2.1 (fun m => cover_left (cov m)),ir h.2.2 (fun m => cover_right (cov m))⟩
    obtain ⟨a,ha,_,min⟩ := separator_value h.1 (cov ⟨b,hb⟩)
    exact ⟨a,ha,min b hb⟩

structure MovingCut where
  atZero : ℝ
  moving : ℝ→ℝ
  tends : Tendsto moving PositiveLimit (𝓝 atZero)

inductive MovingIndex
  | stop
  | bucket (lines : Finset Point) (t : MovingIndex)
  | cut (c : MovingCut) (l r : MovingIndex)

namespace MovingIndex

def nominal : MovingIndex→Index
  | .stop => .stop
  | .bucket B t => .bucket B t.nominal
  | .cut c l r => .cut c.atZero l.nominal r.nominal

def specialize (v : Point→Point) (η : ℝ) : MovingIndex→Index
  | .stop => .stop
  | .bucket B t => .bucket (B.image v) (t.specialize v η)
  | .cut c l r => .cut (c.moving η) (l.specialize v η) (r.specialize v η)

theorem path_eventual (t : MovingIndex) (v : ℝ→Point→Point) (x : ℝ) :
    ∀ᶠ u in 𝓝[>] x, ∀ᶠ η in PositiveLimit,
      (t.specialize (v η) η).path u=(t.nominal.path x).image (v η) := by
  induction t with
  | stop => exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => by simp [nominal,specialize,Index.path]
  | bucket B t ih =>
    filter_upwards [ih] with u agree
    filter_upwards [agree] with η same
    simp [nominal,specialize,Index.path,same,Finset.image_union]
  | cut c l r il ir =>
    by_cases cmp : x<c.atZero
    · filter_upwards [Ioo_mem_nhdsGT cmp,il] with u hu agree
      have below := tendsto_const_nhds.eventually_lt c.tends hu.2
      filter_upwards [below,agree] with η left branch
      simp [nominal,specialize,Index.path,cmp,left,branch]
    · filter_upwards [self_mem_nhdsWithin (s:=Ioi x),ir] with u hu agree
      have above := c.tends.eventually_lt tendsto_const_nhds ((le_of_not_gt cmp).trans_lt hu)
      filter_upwards [above,agree] with η right branch
      simp [nominal,specialize,Index.path,cmp,right.not_gt,branch]

def Lift (tag : Point→ℕ) := lift (serialError tag)

theorem point_limit (tag : Point→ℕ) (p : Point) :
    Tendsto (fun η => Lift tag η p) PositiveLimit (𝓝 p) :=
  tendsto_const_nhds.prodMk_nhds (lift_height_tendsto (serialError_tendsto tag p))

theorem dual_limit (tag : Point→ℕ) (p : Point) {c : ℝ→ℝ} {x : ℝ} (h : Tendsto c PositiveLimit (𝓝 x)) :
    Tendsto (fun η => dual (Lift tag η p) (c η)) PositiveLimit (𝓝 (dual p x)) :=
  (tendsto_const_nhds.mul h).sub (lift_height_tendsto (serialError_tendsto tag p))

theorem moving_subset {B S : Finset Point} {tag : Point→ℕ}
    (h : ∀ᶠ η in PositiveLimit, B.image (Lift tag η)⊆S.image (Lift tag η)) : B⊆S := by
  intro p hp; by_contra past
  have off : ∀ᶠ η in PositiveLimit, ∀ q ∈ S, Lift tag η p≠Lift tag η q := by
    refine (eventually_all_finset _).mpr fun q hq => ?_
    have ne : p≠q := fun eq => past (eq ▸ hq)
    exact ((point_limit tag p).prodMk_nhds (point_limit tag q)) (isClosed_diagonal.isOpen_compl.mem_nhds ne)
  obtain ⟨η,against,sub⟩ := (off.and h).exists
  obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp (sub (Finset.mem_image_of_mem _ hp))
  exact against q hq eq.symm

theorem moving_dominates {S A : Finset Point} {tag : Point→ℕ} {c : ℝ→ℝ} {x : ℝ}
    (lim : Tendsto c PositiveLimit (𝓝 x))
    (h : ∀ᶠ η in PositiveLimit, Dominates (S.image (Lift tag η)) (A.image (Lift tag η)) (c η)) :
    Dominates S A x := by
  intro b hb
  by_contra! strict
  have worse := (eventually_all_finset A).mpr fun a ha =>
    (dual_limit tag b lim).eventually_lt (dual_limit tag a lim) (strict a ha)
  obtain ⟨η,all_,dom⟩ := (worse.and h).exists
  obtain ⟨_,found,better⟩ := dom _ (Finset.mem_image_of_mem _ hb)
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp found
  exact (all_ _ ha).not_ge better

theorem anchors {t : MovingIndex} {S A : Finset Point} {tag : Point→ℕ}
    (prior : ∀ᶠ η in PositiveLimit, (t.specialize (Lift tag η) η).Anchored
      (S.image (Lift tag η)) (A.image (Lift tag η))) : t.nominal.Anchored S A := by
  induction t generalizing A with
  | stop => trivial
  | bucket B t ih =>
    refine ⟨moving_subset (prior.mono fun _ h => h.1),ih ?_⟩
    filter_upwards [prior] with η h
    simpa only [Finset.image_union] using h.2
  | cut c l r il ir =>
    exact ⟨moving_dominates c.tends (prior.mono fun _ h => h.1),
      il (prior.mono fun _ h => h.2.1),ir (prior.mono fun _ h => h.2.2)⟩

theorem paths {t : MovingIndex} {S : Finset Point} {tag : Point→ℕ}
    (h : ∀ᶠ η in PositiveLimit, ∀ u, Dominates (S.image (Lift tag η)) ((t.specialize (Lift tag η) η).path u) u) (x : ℝ) :
    Dominates S (t.nominal.path x) x := by
  intro b hb; by_contra! strict
  have derivative (p : Point) : Tendsto (dual p) (𝓝[>] x) (𝓝 (dual p x)) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((continuous_const.mul continuous_id).sub continuous_const).continuousAt
  have larger := (eventually_all_finset (t.nominal.path x)).mpr fun a ha =>
    (derivative b).eventually_lt (derivative a) (strict a ha)
  obtain ⟨u,strictU,hpath⟩ := (larger.and (t.path_eventual (Lift tag) x)).exists
  have dom := moving_dominates (S:=S) (tag:=tag) (c:=fun _ => u) (x:=u) (A:=t.nominal.path x) tendsto_const_nhds (by
    filter_upwards [h,hpath] with η all_ route
    rw [←route];exact all_ u)
  obtain ⟨a,ma,better⟩ := dom b hb
  exact (strictU a ma).not_ge better

theorem query {t : MovingIndex} {S : Finset Point} {tag : Point→ℕ}
    (valid : ∀ᶠ η in PositiveLimit, let tree := t.specialize (Lift tag η) η
       tree.Ordered (S.image (Lift tag η)) univ ∧
       ((S.image (Lift tag η)).Nonempty → tree.Covers (S.image (Lift tag η)) ∅ univ)) :
    LimitQuery S t.nominal := by
  refine ⟨anchors (tag:=tag) (by filter_upwards [valid] with η h;simpa using (t.specialize _ η).anchored_of_ordered h.1 h.2),paths (tag:=tag) ?_⟩
  filter_upwards [valid] with η good u b hb
  have ⟨p,_,eq⟩ := path_min _ good.1 (good.2 ⟨b,hb⟩) (mem_univ u)
  obtain ⟨a,ha,onEnv⟩ := envelope_attained _ p u
  exact ⟨a,ha,onEnv.trans_le (eq ▸ envelope_le hb u)⟩

end MovingIndex
end DCH.IntervalTree
