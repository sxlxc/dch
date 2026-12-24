module

public import DCH.IntervalTree.CachedLayout
public import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Tactic

/-! Permanent left and right endpoint leaves. The order isomorphism
x ↦ x/(1+|x|) represents all finite endpoints strictly between -1 and 1.
Each cached directory separator decodes by y ↦ y/(1-|y|), using real
arithmetic and comparisons. Thus unbounded activity ranges have ordinary
persistent endpoint leaves even during insertion of new extreme keys. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels
open Set BTree.Cached

def finite (x : ℝ) : ℝ := x/(1+|x|)
def decode (y : ℝ) : ℝ := y/(1-|y|)
def encode : EReal → ℝ := EReal.rec (-1) finite 1

theorem finite_eq (x : ℝ) : finite x = (orderIsoIooNegOneOne ℝ x).val := by
  unfold orderIsoIooNegOneOne
  rfl

theorem finite_range (x : ℝ) : finite x ∈ Ioo (-1) 1 := finite_eq x ▸ (orderIsoIooNegOneOne ℝ x).property
theorem decode_eq {y : ℝ} (inside : y ∈ Ioo (-1) 1) :
    decode y = (orderIsoIooNegOneOne ℝ).symm ⟨y,inside⟩ := by
  unfold orderIsoIooNegOneOne; rfl

@[simp] theorem finite_decode {y : ℝ} (inside : y ∈ Ioo (-1) 1) : finite (decode y) = y := by
  rw [finite_eq,decode_eq inside,(orderIsoIooNegOneOne ℝ).apply_symm_apply]
@[simp] theorem decode_finite (x : ℝ) : decode (finite x) = x := by
  rw [decode_eq (finite_range x)]
  exact (orderIsoIooNegOneOne ℝ).injective (Subtype.ext (by simp [←finite_eq]))

@[simp] theorem encode_coe (x : ℝ) : encode x = finite x := rfl
@[simp] theorem encode_bot : encode ⊥ = -1 := rfl
@[simp] theorem encode_top : encode ⊤ = 1 := rfl

theorem strict : StrictMono encode := by
  intro a b lt
  induction a with
  | bot =>
    induction b with
    | bot => exact (lt_irrefl _ lt).elim
    | coe x => exact (finite_range x).1
    | top => exact (by norm_num : (-1 : ℝ) < 1)
  | coe x =>
    induction b with
    | bot => exact (not_lt_bot lt).elim
    | coe y =>
      change finite x < finite y
      rw [finite_eq,finite_eq]
      exact (orderIsoIooNegOneOne ℝ).strictMono (EReal.coe_lt_coe_iff.mp lt)
    | top => exact (finite_range x).2
  | top => exact (not_top_lt lt).elim

def encodeRange (I : Range) : Range := ⟨encode I.lo,encode I.hi,EReal.coe_le_coe_iff.mpr (strict.monotone I.sorted)⟩

theorem range_correct (I : Range) (x : ℝ) : finite x ∈ (encodeRange I).points ↔ x ∈ I.points := by
  change ((↑(encode I.lo) : EReal) ≤ ↑(finite x) ∧ (↑(finite x) : EReal) ≤ ↑(encode I.hi)) ↔ _
  rw [EReal.coe_le_coe_iff,EReal.coe_le_coe_iff,←encode_coe,strict.le_iff_le,strict.le_iff_le]
  rfl

def decoded {ν : Type*} : Layout ν → Layout ν
  | .stop => .stop
  | .slot k t => .slot k (decoded t)
  | .cut k l r => .cut (decode k) (decoded l) (decoded r)

def Inside {ν : Type*} : Layout ν → Prop
  | .stop => True
  | .slot _ t => Inside t
  | .cut k l r => k ∈ Ioo (-1) 1 ∧ Inside l ∧ Inside r

theorem canonical {ν : Type*} (t : Layout ν) (bounds : Inside t) (I : Range) :
    ((decoded t).canonical I) = t.canonical (encodeRange I) := by
  induction t with
  | stop => rfl
  | slot u t ih => simp [decoded,Layout.canonical,ih bounds]
  | cut k l r il ir =>
    have cmpR : I.hi < ↑(decode k) ↔ (encodeRange I).hi < ↑k := by
      change _ ↔ (↑(encode I.hi) : EReal) < (k : ℝ)
      rw [EReal.coe_lt_coe_iff,←strict.lt_iff_lt,encode_coe,finite_decode bounds.1]
    have cmpL : (decode k : EReal) < I.lo ↔ (k : EReal) < (encodeRange I).lo := by
      change _ ↔ (k : EReal) < ↑(encode I.lo)
      rw [EReal.coe_lt_coe_iff,←strict.lt_iff_lt,encode_coe,finite_decode bounds.1]
    simp [decoded,Layout.canonical,cmpR,cmpL,il bounds.2.1,ir bounds.2.2]

/-- The two sentinels are installed before the historical endpoint
stream. A finite endpoint can never replace either sentinel. -/
def tree (g : ℕ) (keys : List ℝ) := Root.run g ((keys.map finite)++[-1,1])

theorem tree_keys {g} (hg : 2 ≤ g) (xs : List ℝ) :
    let t := (tree g xs).ret
    t.Valid g ∧ ∀ x : EReal, encode x ∈ t.keys ↔ x = ⊥ ∨ x = ⊤ ∨ ∃ z ∈ xs, (z : EReal) = x := by
  obtain ⟨wf,eq⟩ := Root.run_correct hg ((xs.map finite)++[-1,1])
  refine ⟨wf,?_⟩
  intro x
  have mem := Finset.ext_iff.mp eq (encode x)
  simp only [List.mem_toFinset,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at mem
  rw [show (tree g xs).ret.keys = (Root.run g ((xs.map finite)++[-1,1])).ret.keys from rfl,mem]
  have a : encode x = -1 ↔ x = ⊥ := by rw [←encode_bot]; exact strict.injective.eq_iff
  have b : encode x = 1 ↔ x = ⊤ := by rw [←encode_top]; exact strict.injective.eq_iff
  have e (z : ℝ) : finite z = encode x ↔ (z : EReal) = x := by rw [←encode_coe]; exact strict.injective.eq_iff
  simp only [a,b,e]; rw [or_comm,or_assoc]

end DCH.IntervalTree.Sentinels
