module

public import DCH.GeneralPosition
public import DCH.Perturb.Generic
import Mathlib.Tactic

/-! Finite trace perturbations for the genericity tests of §4. For a
triple of distinct pair lines, two pairs with a common endpoint already
force their only possible meeting point. Thus only six distinct endpoints
need a genuine three-line determinant. -/

@[expose] public section
noncomputable section
namespace DCH.Perturb
open Set Filter MvPolynomial
open scoped Topology

abbrev Triple := Point × Point × Point
abbrev Pair := Point × Point

/-- Homogeneous line coefficients through a pair whose abscissas are fixed and
whose ordinates are the polynomial variables. -/
def coeffA (u : Pair) : MvPolynomial Point ℝ := X u.2 - X u.1
def coeffB (u : Pair) : MvPolynomial Point ℝ := C (u.1.1 - u.2.1)
def coeffC (u : Pair) : MvPolynomial Point ℝ := C u.2.1 * X u.1 - C u.1.1 * X u.2

def orient (t : Triple) : MvPolynomial Point ℝ :=
  coeffA (t.1,t.2.1) * C t.2.2.1 + coeffB (t.1,t.2.1) * X t.2.2 + coeffC (t.1,t.2.1)

def detLines (u v w : Pair) :=
  coeffA u*(coeffB v*coeffC w-coeffC v*coeffB w) -
  coeffB u*(coeffA v*coeffC w-coeffC v*coeffA w) +
  coeffC u*(coeffA v*coeffB w-coeffB v*coeffA w)

theorem orient_ne_zero {a b c : Point} (hab : a.1 ≠ b.1) (hac : a ≠ c) (hbc : b ≠ c) :
    orient (a,b,c) ≠ 0 := by
  classical
  intro hz
  have h := congrArg (MvPolynomial.eval (fun p => if p = c then 1 else 0)) hz
  simp [orient,coeffA,coeffB,coeffC,hac,hbc,sub_ne_zero.mpr hab] at h

def distinctEnds (u v w : Pair) :=
  [u.1,u.2,v.1,v.2,w.1,w.2].Nodup

theorem detLines_ne_zero {a b c d f g : Point} (hx : a.1 ≠ b.1) (hy : c.1 ≠ d.1)
    (hz : f.1 ≠ g.1) (hn : distinctEnds (a,b) (c,d) (f,g)) :
    detLines (a,b) (c,d) (f,g) ≠ 0 := by
  classical
  dsimp [distinctEnds] at hn
  simp only [List.nodup_cons,List.mem_cons,not_or] at hn
  let E := fun p : Point => if p = a ∨ p = b then (0:ℝ) else if p = c ∨ p = d then 1 else p.1
  have hfa : f ≠ a := by tauto
  have hfb : f ≠ b := by tauto
  have hfc : f ≠ c := by tauto
  have hfd : f ≠ d := by tauto
  have hga : g ≠ a := by tauto
  have hgb : g ≠ b := by tauto
  have hgc : g ≠ c := by tauto
  have hgd : g ≠ d := by tauto
  have hca : c ≠ a := by tauto
  have hcb : c ≠ b := by tauto
  have hda : d ≠ a := by tauto
  have hdb : d ≠ b := by tauto
  intro he
  have h := congrArg (MvPolynomial.eval E) he
  simp [detLines,coeffA,coeffB,coeffC,E,hca,hcb,hda,hdb,hfa,hfb,hfc,hfd,hga,hgb,hgc,hgd] at h
  exact h.elim (sub_ne_zero.mpr hx) (fun h => h.elim (sub_ne_zero.mpr hy.symm) (sub_ne_zero.mpr hz.symm))

private theorem line_coeff {u : Pair} {l : Point} {E : Point → ℝ}
    (h₁ : OnLine l (u.1.1,E u.1)) (h₂ : OnLine l (u.2.1,E u.2)) :
    (MvPolynomial.eval E (coeffA u) = -(u.1.1-u.2.1)*l.1) ∧
    (MvPolynomial.eval E (coeffC u) = (u.1.1-u.2.1)*l.2) := by
  simp only [OnLine,dual] at h₁ h₂
  simp [coeffA,coeffC,← h₁,← h₂]
  constructor <;> ring

theorem orient_of_line {a b c l : Point} {E : Point → ℝ} (ha : OnLine l (a.1,E a))
    (hb : OnLine l (b.1,E b)) (hc : OnLine l (c.1,E c)) :
    MvPolynomial.eval E (orient (a,b,c)) = 0 := by
  have hh := line_coeff (u := (a,b)) ha hb
  simp only [orient,map_add,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,hh.1,hh.2,coeffB]
  change l.1*c.1-l.2 = E c at hc
  rw [← hc]
  ring

theorem detLines_of_concurrent {u v w : Pair} {a b c z : Point} {E : Point → ℝ}
    (ha : OnLine a (u.1.1,E u.1)) (ha' : OnLine a (u.2.1,E u.2))
    (hb : OnLine b (v.1.1,E v.1)) (hb' : OnLine b (v.2.1,E v.2))
    (hc : OnLine c (w.1.1,E w.1)) (hc' : OnLine c (w.2.1,E w.2))
    (h₁ : OnLine a z) (h₂ : OnLine b z) (h₃ : OnLine c z) :
    MvPolynomial.eval E (detLines u v w) = 0 := by
  obtain ⟨au,cu⟩ := line_coeff ha ha'
  obtain ⟨av,cv⟩ := line_coeff hb hb'
  obtain ⟨aw,cw⟩ := line_coeff hc hc'
  simp only [detLines,map_add,map_sub,map_mul,au,cu,av,cv,aw,cw,coeffB,MvPolynomial.eval_C]
  dsimp [OnLine,dual] at h₁ h₂ h₃
  rw [show a.2 = a.1*z.1-z.2 by linarith,show b.2 = b.1*z.1-z.2 by linarith,
    show c.2 = c.1*z.1-z.2 by linarith]
  ring

private theorem common_point_unique {a b p q : Point} (hne : a ≠ b)
    (hap : OnLine a p) (hbp : OnLine b p) (haq : OnLine a q) (hbq : OnLine b q) :
    p = q := by
  dsimp [OnLine,dual] at *
  have slope : a.1 ≠ b.1 := by
    intro he
    rw [he] at hap
    exact hne (Prod.ext he (by linarith))
  have eqx : p.1 = q.1 := by
    have hz : (a.1-b.1)*(p.1-q.1) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr slope))
  rw [eqx] at hap
  exact Prod.ext eqx (by linarith)

def conditions (S : Finset Point) : Finset (MvPolynomial Point ℝ) :=
  let pairs := S ×ˢ S
  let triples := S ×ˢ (S ×ˢ S)
  let lines := pairs ×ˢ (pairs ×ˢ pairs)
  (triples.image orient ∪ lines.image (fun (t : Pair × Pair × Pair) =>
    detLines t.1 t.2.1 t.2.2)).erase 0

/-- Nonvanishing of the orientation and pair-line determinants suffices for
general position, for any ordinate assignment with the original abscissas. -/
theorem position_of_conditions (S : Finset Point) (hx : (↑S : Set Point).InjOn Prod.fst)
    (E : Point → ℝ) (hok : ∀ P ∈ conditions S, MvPolynomial.eval E P ≠ 0) :
    GeneralPosition (S.image (fun p => (p.1,E p))) := by
  classical
  let m := fun p : Point => (p.1,E p)
  have image_pair {l : Point} (hl : PairLine (S.image m) l) :
      ∃ p ∈ S, ∃ q ∈ S, p.1 ≠ q.1 ∧ OnLine l (m p) ∧ OnLine l (m q) := by
    obtain ⟨a,ha,b,hb,hab,hal,hbl⟩ := hl
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hb
    exact ⟨p,hp,q,hq,fun he => hab (congrArg m (hx hp hq he)),hal,hbl⟩
  constructor
  · intro a ha b hb
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hb
    exact fun h => congrArg m (hx hp hq h)
  · intro l a ha b hb c hc hla hlb hlc
    obtain ⟨a₀,hA,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b₀,hB,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨c₀,hC,rfl⟩ := Finset.mem_image.mp hc
    by_contra! hn
    have h₁ : a₀.1 ≠ b₀.1 := fun h => hn.1 (congrArg m (hx hA hB h))
    have h₂ : a₀ ≠ c₀ := fun h => hn.2.1 (congrArg m h)
    have h₃ : b₀ ≠ c₀ := fun h => hn.2.2 (congrArg m h)
    have mem : orient (a₀,b₀,c₀) ∈ conditions S := Finset.mem_erase.mpr ⟨orient_ne_zero h₁ h₂ h₃,
      Finset.mem_union_left _ (Finset.mem_image_of_mem orient
        (Finset.mem_product.mpr ⟨hA,Finset.mem_product.mpr ⟨hB,hC⟩⟩))⟩
    exact hok _ mem (orient_of_line (E := E) hla hlb hlc)
  · intro a b c ha hb hc hab hac hbc z hza hzb hzc
    obtain ⟨p,hp,q,hq,hpq,hpa,hqa⟩ := image_pair ha
    obtain ⟨r,hr,s,hs,hrs,hrb,hsb⟩ := image_pair hb
    obtain ⟨u,hu,v,hv,huv,huc,hvc⟩ := image_pair hc
    by_contra hn
    have apart {i j k l : Point} (hij : i ≠ j) (hzi : OnLine i z) (hzj : OnLine j z)
        (hk : k ∈ S) (hi : OnLine i (m k)) (hj : OnLine j (m l)) : k ≠ l := by
      rintro rfl
      have he := common_point_unique hij hzi hzj hi hj
      exact hn (he ▸ Finset.mem_image_of_mem _ hk)
    have nd : distinctEnds (p,q) (r,s) (u,v) := by
      simp only [distinctEnds,List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,
        List.nodup_nil,not_or,and_true]
      exact ⟨⟨fun h => hpq (congrArg Prod.fst h),apart hab hza hzb hp hpa hrb,
          apart hab hza hzb hp hpa hsb,apart hac hza hzc hp hpa huc,apart hac hza hzc hp hpa hvc⟩,
        ⟨apart hab hza hzb hq hqa hrb,apart hab hza hzb hq hqa hsb,apart hac hza hzc hq hqa huc,
          apart hac hza hzc hq hqa hvc⟩,⟨fun h => hrs (congrArg Prod.fst h),
          apart hbc hzb hzc hr hrb huc,apart hbc hzb hzc hr hrb hvc⟩,
        ⟨apart hbc hzb hzc hs hsb huc,apart hbc hzb hzc hs hsb hvc⟩,
        fun h => huv (congrArg Prod.fst h)⟩
    have memPair {i j : Point} (hi : i ∈ S) (hj : j ∈ S) : (i,j) ∈ S ×ˢ S :=
      Finset.mem_product.mpr ⟨hi,hj⟩
    let pairs := S ×ˢ S
    let key : Pair × Pair × Pair := ((p,q),(r,s),(u,v))
    have hm : key ∈ pairs ×ˢ (pairs ×ˢ pairs) := Finset.mem_product.mpr
      ⟨memPair hp hq,Finset.mem_product.mpr ⟨memPair hr hs,memPair hu hv⟩⟩
    have hi := Finset.mem_image_of_mem (fun (t : Pair × Pair × Pair) =>
      detLines t.1 t.2.1 t.2.2) hm
    have mem : detLines (p,q) (r,s) (u,v) ∈ conditions S :=
      Finset.mem_erase.mpr ⟨detLines_ne_zero hpq hrs huv nd,Finset.mem_union_right _ hi⟩
    exact hok _ mem (detLines_of_concurrent (u := (p,q)) (v := (r,s)) (w := (u,v)) (E := E) hpa hqa hrb hsb huc hvc hza hzb hzc)

/-- One cubic displacement per record puts *every* subset of the input
universe in corrected general position, while preserving all strict upper
vertex identities. The coefficients exist simultaneously, independently
of η. This does not supply an online rule for assigning those coefficients. -/
theorem generic_position (S : Finset Point) (hx : (↑S : Set Point).InjOn Prod.fst) :
    ∃ w : Point → ℝ, ∀ᶠ η in PositiveLimit, ∀ T ⊆ S,
      let move := lift (fun a t => t*w a) η
      GeneralPosition (T.image move) ∧ UpperChain (T.image move) = (UpperChain T).map move := by
  classical
  obtain ⟨w,hw,havoid⟩ := generic_lift (conditions S) (fun _ h => (Finset.mem_erase.mp h).1)
  refine ⟨w,?_⟩
  filter_upwards [havoid,upperChain_lift S (fun a t => t*w a) (fun p _ => hw p)] with η hok hchain
  let move := lift (fun a t => t*w a) η
  have gp := position_of_conditions S hx (fun p => (move p).2) hok
  exact fun T hT => ⟨gp.mono (Finset.image_subset_image hT),hchain T hT⟩

end DCH.Perturb
