module

public import DCH.Unified.Barrier
public import DCH.Machine.RegisterMap
public import DCH.Merger.Machine.BridgeScript
public import DCH.Perturb.FixedRecords
public import DCH.Merger.TieSignals
public import DCH.Merger.TieGuardForm
public import DCH.Merger.TieField
public import DCH.Merger.TieGuard
import Mathlib.Tactic

/-! Ultrafilter-free symbolic geometric predicate routines at `F = 10`.
Points carry unperturbed `(x, y)` coordinates plus an 11-valued finite tag
(`left`, `right`, `demoted`, or one of the 8 `Rim.Frame` boundary sentinels).
Explicit finite tag branching unpacks each operand in registers (zero heap
allocations, zero heap mutations), and every geometric predicate compiles via
`Perturb.Fixed` over `levels := Tie.horizon.curry Tie.dust` (`levels.NeBot`),
eliminating the second horizon and all ultrafilters. -/

@[expose] public section
noncomputable section

open Filter DCH DCH.PointerMachine DCH.Merger
open DCH.Merger.Physical.BridgeCode (Atom Script)
open DCH.Perturb (HasSign)
open DCH.Perturb.Fixed
open DCH.Perturb.Sparse.Physical (encode)
open scoped Classical Polynomial Topology

namespace DCH.Unified.Merger.PerturbCmp

/-! ### Parameter filter (zero ultrafilter) -/

abbrev Params := Tie.Horizon × Tie.Dust

def levels : Filter Params := Tie.horizon.curry Tie.dust

instance levels_neBot : levels.NeBot := by unfold levels; infer_instance

abbrev signals := Perturb.Fixed.both Tie.roll Tie.displacements

theorem signals_ok : Perturb.Fixed.Compiles levels signals :=
  Tie.roll_ok.pair Tie.dust_ok

/-! ### Finite point & 8 boundary sentinel tags -/

def boundaryOfIdx (k : Fin 8) : Tie.Boundary :=
  if k.val = 0 then ⟨.inner, false⟩
  else if k.val = 1 then ⟨.inner, true⟩
  else if k.val = 2 then ⟨.gate, false⟩
  else if k.val = 3 then ⟨.gate, true⟩
  else if k.val = 4 then ⟨.outer, false⟩
  else if k.val = 5 then ⟨.outer, true⟩
  else if k.val = 6 then ⟨.hidden, false⟩
  else ⟨.hidden, true⟩

def boundaryIdx : Tie.Boundary → Fin 8
  | ⟨.inner, false⟩ => ⟨0, by decide⟩
  | ⟨.inner, true⟩ => ⟨1, by decide⟩
  | ⟨.gate, false⟩ => ⟨2, by decide⟩
  | ⟨.gate, true⟩ => ⟨3, by decide⟩
  | ⟨.outer, false⟩ => ⟨4, by decide⟩
  | ⟨.outer, true⟩ => ⟨5, by decide⟩
  | ⟨.hidden, false⟩ => ⟨6, by decide⟩
  | ⟨.hidden, true⟩ => ⟨7, by decide⟩

@[simp] theorem boundaryOfIdx_idx (b : Tie.Boundary) :
    boundaryOfIdx (boundaryIdx b) = b := by
  rcases b with ⟨l, e⟩; cases l <;> cases e <;> rfl

@[simp] theorem boundaryIdx_ofIdx (k : Fin 8) :
    boundaryIdx (boundaryOfIdx k) = k := by
  fin_cases k <;> rfl

def boundaryLevel (b : Tie.Boundary) : Tie.Level :=
  match b.layer with
  | .inner | .outer => .high
  | .gate | .hidden => .right

inductive Tag where
  | left
  | right
  | demoted
  | boundary (b : Tie.Boundary)
  deriving DecidableEq

namespace Tag

def code : Tag → ℕ
  | .left => 0
  | .right => 1
  | .demoted => 2
  | .boundary b => 3 + (boundaryIdx b).val

def ofFin (n : Fin 11) : Tag :=
  if n.val = 0 then .left
  else if n.val = 1 then .right
  else if n.val = 2 then .demoted
  else if hk : n.val - 3 < 8 then .boundary (boundaryOfIdx ⟨n.val - 3, hk⟩)
  else .left

theorem code_lt (t : Tag) : t.code < 11 := by
  cases t with
  | left | right | demoted => decide
  | boundary b => simp only [code]; have := (boundaryIdx b).isLt; omega

@[simp] theorem ofFin_code (t : Tag) : ofFin ⟨t.code, t.code_lt⟩ = t := by
  cases t with
  | left | right | demoted => rfl
  | boundary b =>
    rcases b with ⟨l, e⟩; cases l <;> cases e <;> rfl

theorem code_injective : Function.Injective code := by
  intro a b h
  have h1 := congrArg (fun n => if hn : n < 11 then ofFin ⟨n, hn⟩ else .left) h
  simpa [code_lt] using h1

instance : Fintype Tag where
  elems := (Finset.univ : Finset (Fin 11)).image ofFin
  complete t := Finset.mem_image.mpr ⟨⟨t.code, t.code_lt⟩, Finset.mem_univ _, ofFin_code t⟩

def isFinite : Tag → Bool
  | .left | .right | .demoted => true
  | .boundary _ => false

def sideVal : Tag → ℝ
  | .right => 1
  | _ => 0

def scoreVal : Tag → ℝ
  | .left => 1
  | .demoted => -1
  | _ => 0

def finVal (t : Tag) : ℝ := if t.isFinite then 1 else 0

def boundVal (k : Fin 8) (t : Tag) : ℝ :=
  if t = .boundary (boundaryOfIdx k) then 1 else 0

def xRank : Tag → ℕ
  | .boundary ⟨.outer, false⟩ => 0
  | .boundary ⟨.hidden, false⟩ => 1
  | .boundary ⟨.gate, false⟩ => 2
  | .boundary ⟨.inner, false⟩ => 3
  | .left | .right | .demoted => 4
  | .boundary ⟨.inner, true⟩ => 5
  | .boundary ⟨.gate, true⟩ => 6
  | .boundary ⟨.hidden, true⟩ => 7
  | .boundary ⟨.outer, true⟩ => 8

end Tag

structure TaggedPoint where
  pt : Point
  tag : Tag
  deriving DecidableEq

def TaggedPoint.eval (t : Params) (p : TaggedPoint) : Point :=
  match p.tag with
  | .left => Tie.image t.2 ⟨p.pt, .high⟩
  | .right => Tie.image t.2 ⟨p.pt, .right⟩
  | .demoted => Tie.image t.2 ⟨p.pt, .low⟩
  | .boundary b => Tie.image t.2 ⟨b.pick (Tie.guards t.1), boundaryLevel b⟩

def activePool (U : Finset Point) : Finset TaggedPoint :=
  (U.image (fun p => ⟨p, .left⟩) ∪ U.image (fun p => ⟨p, .right⟩) ∪
    U.image (fun p => ⟨p, .demoted⟩)) ∪
  (Finset.univ : Finset (Fin 8)).image (fun k => ⟨(0, 0), .boundary (boundaryOfIdx k)⟩)

theorem mem_activePool_left {U : Finset Point} {p : Point} (hp : p ∈ U) :
    ⟨p, .left⟩ ∈ activePool U :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)))

theorem mem_activePool_right {U : Finset Point} {p : Point} (hp : p ∈ U) :
    ⟨p, .right⟩ ∈ activePool U :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)))

theorem mem_activePool_demoted {U : Finset Point} {p : Point} (hp : p ∈ U) :
    ⟨p, .demoted⟩ ∈ activePool U :=
  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))

theorem mem_activePool_boundary (U : Finset Point) (b : Tie.Boundary) :
    ⟨(0, 0), .boundary b⟩ ∈ activePool U :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨boundaryIdx b, Finset.mem_univ _, by simp⟩)

/-- For any finite point set `U`, `∀ᶠ t in levels`, the outer `Rim.Frame` is
suitable for `U` and `Tie.image t.2` realizes a `Tie.Coding` on the framed pool. -/
theorem supported (U : Finset Point) :
    ∀ᶠ t in levels,
      (Tie.guards t.1).Suitable U ∧
      ∃ C : Tie.Coding ((Tie.guards t.1).full U), C.send = Tie.image t.2 := by
  refine eventually_curry_iff.mpr ?_
  filter_upwards [Tie.suitable U] with h hSuit
  filter_upwards [Tie.fixed ((Tie.guards h).full U)] with d hd
  exact ⟨hSuit, hd⟩

/-! ### Per-operand register unpacking (13 scalars per tagged point) -/

def unpackVec (p : TaggedPoint) (j : Fin 13) : ℝ :=
  if j.val = 0 then (if p.tag.isFinite then p.pt.1 else 0)
  else if j.val = 1 then (if p.tag.isFinite then p.pt.2 else 0)
  else if j.val = 2 then p.tag.sideVal
  else if j.val = 3 then p.tag.scoreVal
  else if j.val = 4 then p.tag.finVal
  else if hk : j.val - 5 < 8 then p.tag.boundVal ⟨j.val - 5, hk⟩
  else 0

private theorem unpackVec_0 (p : TaggedPoint) :
    unpackVec p 0 = if p.tag.isFinite then p.pt.1 else 0 := rfl
private theorem unpackVec_1 (p : TaggedPoint) :
    unpackVec p 1 = if p.tag.isFinite then p.pt.2 else 0 := rfl
private theorem unpackVec_2 (p : TaggedPoint) : unpackVec p 2 = p.tag.sideVal := rfl
private theorem unpackVec_3 (p : TaggedPoint) : unpackVec p 3 = p.tag.scoreVal := rfl
private theorem unpackVec_4 (p : TaggedPoint) : unpackVec p 4 = p.tag.finVal := rfl
private theorem unpackVec_bound (p : TaggedPoint) (b : Fin 8) :
    unpackVec p (Fin.natAdd 5 b) = p.tag.boundVal b := by
  have hb := b.isLt
  have h1 : 5 + b.val ≠ 0 := by omega
  have h2 : 5 + b.val ≠ 1 := by omega
  have h3 : 5 + b.val ≠ 2 := by omega
  have h4 : 5 + b.val ≠ 3 := by omega
  have h5 : 5 + b.val ≠ 4 := by omega
  have h6 : 5 + b.val - 5 < 8 := by omega
  change (if 5 + b.val = 0 then _ else if 5 + b.val = 1 then _ else if 5 + b.val = 2 then _
    else if 5 + b.val = 3 then _ else if 5 + b.val = 4 then _
    else if hk : 5 + b.val - 5 < 8 then p.tag.boundVal ⟨5 + b.val - 5, hk⟩ else 0) = _
  simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte, ↓reduceDIte]
  have hfin : (⟨5 + b.val - 5, h6⟩ : Fin 8) = b := Fin.ext (by dsimp only; omega)
  rw [hfin]

def packArgs {k : ℕ} (args : Fin k → TaggedPoint) : Fin (13 * k) → ℝ :=
  fun idx => unpackVec (args ⟨idx.val / 13, by have := idx.isLt; omega⟩)
    ⟨idx.val % 13, Nat.mod_lt _ (by decide)⟩

theorem packArgs_slot {k : ℕ} (args : Fin k → TaggedPoint) (i : Fin k) (j : Fin 13) :
    packArgs args ⟨13 * i.val + j.val, by omega⟩ = unpackVec (args i) j := by
  have hj : j.val < 13 := j.isLt
  have hdiv : (13 * i.val + j.val) / 13 = i.val := by omega
  have hmod : (13 * i.val + j.val) % 13 = j.val := by omega
  dsimp only [packArgs]
  simp only [hdiv, hmod, Fin.eta]

/-! ### Polynomial `PairForm` for an unpacked operand over `signals` -/

def argSlot {k : ℕ} (i : Fin k) (j : Fin 13) : Fin (13 * k) :=
  ⟨13 * i.val + j.val, by omega⟩

private def unpackedPoint {k : ℕ} (i : Fin k) (v : Fin (13 * k) → ℝ) (t : Params) : Point :=
  (v (argSlot i 4) * (v (argSlot i 0) + v (argSlot i 2) * t.2.2.1) +
    ∑ b : Fin 8, v (argSlot i (Fin.natAdd 5 b)) *
      (Tie.image t.2 ⟨(boundaryOfIdx b).pick (Tie.guards t.1),
        boundaryLevel (boundaryOfIdx b)⟩).1,
   v (argSlot i 4) *
     ((v (argSlot i 1) + t.2.1 ^ 2 * (v (argSlot i 0) ^ 2 + t.2.1 * v (argSlot i 3))) +
       t.2.2.2.2 ^ 2 * ((v (argSlot i 0) + v (argSlot i 2) * t.2.2.1) ^ 2 +
         t.2.2.2.2 * Perturb.Fixed.weight t.2.2.2.1
           (v (argSlot i 0) + v (argSlot i 2) * t.2.2.1,
            v (argSlot i 1) + t.2.1 ^ 2 * (v (argSlot i 0) ^ 2 + t.2.1 * v (argSlot i 3))))) +
    ∑ b : Fin 8, v (argSlot i (Fin.natAdd 5 b)) *
      (Tie.image t.2 ⟨(boundaryOfIdx b).pick (Tie.guards t.1),
        boundaryLevel (boundaryOfIdx b)⟩).2)

private theorem operandForm {k : ℕ} (i : Fin k) :
    Tie.PairForm signals (unpackedPoint i) := by
  have e : Follows signals Tie.displacements Prod.snd := Perturb.Fixed.right
  have u : Form signals (fun (_ : Fin (13 * k) → ℝ) (t : Params) => t.2.1) :=
    (e.trans Perturb.Fixed.left).load ()
  have vS : Form signals (fun (_ : Fin (13 * k) → ℝ) (t : Params) => t.2.2.1) :=
    ((e.trans Perturb.Fixed.right).trans Perturb.Fixed.left).load ()
  have fg := (e.trans Perturb.Fixed.right).trans Perturb.Fixed.right
  have coeffs : Follows signals (Perturb.Fixed.coordinates 6) (fun (t : Params) => t.2.2.2.1) :=
    fg.trans Perturb.Fixed.left
  have z : Form signals (fun (_ : Fin (13 * k) → ℝ) (t : Params) => t.2.2.2.2) :=
    (fg.trans Perturb.Fixed.right).load ()
  have px : Form signals (fun (v : Fin (13 * k) → ℝ) (_ : Params) => v (argSlot i 0)) := Form.input (argSlot i 0)
  have py : Form signals (fun (v : Fin (13 * k) → ℝ) (_ : Params) => v (argSlot i 1)) := Form.input (argSlot i 1)
  have side : Form signals (fun (v : Fin (13 * k) → ℝ) (_ : Params) => v (argSlot i 2)) := Form.input (argSlot i 2)
  have score : Form signals (fun (v : Fin (13 * k) → ℝ) (_ : Params) => v (argSlot i 3)) := Form.input (argSlot i 3)
  have hFin : Form signals (fun (v : Fin (13 * k) → ℝ) (_ : Params) => v (argSlot i 4)) := Form.input (argSlot i 4)
  have xf := px.add (side.mul vS)
  have y0 := py.add ((u.pow 2).mul ((px.pow 2).add (u.mul score)))
  have yf := y0.add ((z.pow 2).mul ((xf.pow 2).add (z.mul (Perturb.Fixed.polynomial_weight xf coeffs))))
  have hB (b : Fin 8) :
      Tie.PairForm signals (fun (_ : Fin (13 * k) → ℝ) (t : Params) =>
        Tie.image t.2 ⟨(boundaryOfIdx b).pick (Tie.guards t.1),
          boundaryLevel (boundaryOfIdx b)⟩) :=
    Tie.adjust Perturb.Fixed.right (Tie.boundary Perturb.Fixed.left (boundaryOfIdx b))
      (boundaryLevel (boundaryOfIdx b))
  have hxSum := Tie.scalar_sum (fun b : Fin 8 => (Form.input (argSlot i (Fin.natAdd 5 b))).mul (hB b).x) Finset.univ
  have hySum := Tie.scalar_sum (fun b : Fin 8 => (Form.input (argSlot i (Fin.natAdd 5 b))).mul (hB b).y) Finset.univ
  exact ⟨(hFin.mul xf).add hxSum, (hFin.mul yf).add hySum⟩

private theorem eval_unpacked_eq {k : ℕ} (args : Fin k → TaggedPoint) (i : Fin k) (t : Params) :
    unpackedPoint i (packArgs args) t = (args i).eval t := by
  dsimp only [unpackedPoint, argSlot]
  simp only [packArgs_slot, unpackVec_0, unpackVec_1, unpackVec_2, unpackVec_3, unpackVec_4,
    unpackVec_bound]
  rcases args i with ⟨⟨ax, ay⟩, tag⟩
  cases tag with
  | left =>
    have hb : ∀ b : Fin 8, Tag.left.boundVal b = 0 := fun b => by dsimp only [Tag.boundVal]; simp
    simp only [hb, zero_mul, Finset.sum_const_zero, add_zero]
    dsimp only [Tag.isFinite, Tag.sideVal, Tag.scoreVal, Tag.finVal, TaggedPoint.eval]
    simp only [↓reduceIte, zero_mul, add_zero, one_mul, Tie.image, Perturb.Fixed.move,
      Perturb.lift, Tie.shift, Tie.up, Tie.Mark.x, Tie.Mark.y, Tie.Mark.side, Tie.Mark.score,
      Tie.Level.side, Tie.Level.score, Bool.false_eq_true]
  | right =>
    have hb : ∀ b : Fin 8, Tag.right.boundVal b = 0 := fun b => by dsimp only [Tag.boundVal]; simp
    simp only [hb, zero_mul, Finset.sum_const_zero, add_zero]
    dsimp only [Tag.isFinite, Tag.sideVal, Tag.scoreVal, Tag.finVal, TaggedPoint.eval]
    simp only [↓reduceIte, one_mul, Tie.image, Perturb.Fixed.move,
      Perturb.lift, Tie.shift, Tie.up, Tie.Mark.x, Tie.Mark.y, Tie.Mark.side, Tie.Mark.score,
      Tie.Level.side, Tie.Level.score]
  | demoted =>
    have hb : ∀ b : Fin 8, Tag.demoted.boundVal b = 0 := fun b => by dsimp only [Tag.boundVal]; simp
    simp only [hb, zero_mul, Finset.sum_const_zero, add_zero]
    dsimp only [Tag.isFinite, Tag.sideVal, Tag.scoreVal, Tag.finVal, TaggedPoint.eval]
    simp only [↓reduceIte, zero_mul, add_zero, one_mul, Tie.image, Perturb.Fixed.move,
      Perturb.lift, Tie.shift, Tie.up, Tie.Mark.x, Tie.Mark.y, Tie.Mark.side, Tie.Mark.score,
      Tie.Level.side, Tie.Level.score, Bool.false_eq_true]
  | boundary b =>
    have hsum : ∀ (f : Fin 8 → ℝ),
        (∑ j : Fin 8, (Tag.boundary b).boundVal j * f j) = f (boundaryIdx b) := by
      intro f
      rw [Finset.sum_eq_single (boundaryIdx b)]
      · dsimp only [Tag.boundVal]; simp
      · intro j _ hne
        have : Tag.boundary b ≠ Tag.boundary (boundaryOfIdx j) := by
          intro eq; apply hne
          have hb := Tag.boundary.inj eq
          rw [hb, boundaryIdx_ofIdx]
        dsimp only [Tag.boundVal]; simp [this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    dsimp only [Tag.isFinite, Tag.finVal, TaggedPoint.eval]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]
    exact Prod.ext
      (by simpa using hsum (fun j => (Tie.image t.2 ⟨(boundaryOfIdx j).pick (Tie.guards t.1),
        boundaryLevel (boundaryOfIdx j)⟩).1))
      (by simpa using hsum (fun j => (Tie.image t.2 ⟨(boundaryOfIdx j).pick (Tie.guards t.1),
        boundaryLevel (boundaryOfIdx j)⟩).2))

/-! ### Compiling any polynomial geometric predicate into an `F = 10` routine -/

def evalPoly {k : ℕ} (P : MvPolynomial (Fin k × Bool) ℝ) (pts : Fin k → Point) : ℝ :=
  MvPolynomial.eval (fun j : Fin k × Bool => if j.2 then (pts j.1).2 else (pts j.1).1) P

theorem compile_tape {k : ℕ} (P : MvPolynomial (Fin k × Bool) ℝ) :
    ∃ xs : Perturb.Fixed.Tape (Fin (13 * k)),
      ∀ args : Fin k → TaggedPoint, ∀ᶠ t in levels,
        HasSign (Perturb.Fixed.test (packArgs args) xs) (evalPoly P (fun i => (args i).eval t)) := by
  have hcoord (j : Fin k × Bool) :
      Form signals (fun v t => if j.2 then (unpackedPoint j.1 v t).2 else (unpackedPoint j.1 v t).1) := by
    cases hj : j.2
    · exact (operandForm j.1).x
    · exact (operandForm j.1).y
  obtain ⟨xs, hxs⟩ := (Form.subst hcoord P).compare signals_ok
  refine ⟨xs, fun args => ?_⟩
  filter_upwards [hxs (packArgs args)] with t ht
  have heq : (fun j : Fin k × Bool => if j.2 then (unpackedPoint j.1 (packArgs args) t).2
      else (unpackedPoint j.1 (packArgs args) t).1) =
      (fun j : Fin k × Bool => if j.2 then ((args j.1).eval t).2 else ((args j.1).eval t).1) := by
    funext ⟨i, b⟩
    rw [eval_unpacked_eq]
  simpa [evalPoly, heq] using ht

def predTape {k : ℕ} (P : MvPolynomial (Fin k × Bool) ℝ) : Perturb.Fixed.Tape (Fin (13 * k)) :=
  (compile_tape P).choose

def decidePred {k : ℕ} (P : MvPolynomial (Fin k × Bool) ℝ) (args : Fin k → TaggedPoint) : Ordering :=
  Perturb.Fixed.test (packArgs args) (predTape P)

theorem decidePred_sound {k : ℕ} (P : MvPolynomial (Fin k × Bool) ℝ) (args : Fin k → TaggedPoint) :
    ∀ᶠ t in levels, HasSign (decidePred P args) (evalPoly P (fun i => (args i).eval t)) :=
  (compile_tape P).choose_spec args

/-! ### Explicit finite tag-branching unpacker in `PointerMachine` (`F = 10`) -/

section Unpacker

variable {R : ℕ}

def putC (d : Fin R) (v : ℝ) : Script R 10 := .atom (.assignment (.constant v d))
def copyR (src dst : Fin R) : Script R 10 := .atom (.assignment (.copy src dst))
def readF (base : Fin R) (f : Fin 10) (dst : Fin R) : Script R 10 := .atom (.read base f dst)

private theorem putC_exec (d : Fin R) (v : ℝ) (s : Store R 10) :
    (putC d v).exec s = some (s.put d (.scalar v)) := rfl

private theorem copyR_exec (src dst : Fin R) (s : Store R 10) :
    (copyR src dst).exec s = some (s.put dst (s.reg src)) := rfl

private theorem branch_eq_true {x y : Fin R} {a b : Script R 10} {s : Store R 10}
    (h : s.reg x = s.reg y) :
    (Script.branch (.equal x y) a b).exec s = a.exec s := by
  simp [Script.exec, Comparison.target, h]

private theorem branch_eq_false {x y : Fin R} {a b : Script R 10} {s : Store R 10}
    (h : s.reg x ≠ s.reg y) :
    (Script.branch (.equal x y) a b).exec s = b.exec s := by
  simp [Script.exec, Comparison.target, h]

def zeroSlots (out : Fin 13 → Fin R) : List (Fin 13) → Script R 10
  | [] => .skip
  | j :: js => .seq (putC (out j) 0) (zeroSlots out js)

private theorem zeroSlots_exec (out : Fin 13 → Fin R) (js : List (Fin 13)) (s : Store R 10) :
    ∃ t, (zeroSlots out js).exec s = some t ∧ t.heap = s.heap ∧
      (∀ r, (∀ j ∈ js, out j ≠ r) → t.reg r = s.reg r) ∧
      (∀ j ∈ js, t.reg (out j) = .scalar 0) := by
  induction js generalizing s with
  | nil => exact ⟨s, rfl, rfl, fun _ _ => rfl, by simp⟩
  | cons j js ih =>
    obtain ⟨t, ht, hheap, hkeep, hset⟩ := ih (s.put (out j) (.scalar 0))
    refine ⟨t, by simp [zeroSlots, Script.exec, putC_exec, ht], hheap, ?_, ?_⟩
    · intro r hr
      have hne : out j ≠ r := hr j List.mem_cons_self
      exact (hkeep r (fun a ha => hr a (List.mem_cons_of_mem _ ha))).trans
        (Function.update_of_ne hne.symm ..)
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha'
      · by_cases hsame : ∃ c ∈ js, out c = out a
        · obtain ⟨c, hc, heq⟩ := hsame
          rw [← heq]; exact hset c hc
        · push Not at hsame
          exact (hkeep (out a) hsame).trans (by simp [Store.put])
      · exact hset a ha'

def boundBranch (rtag tmp : Fin R) (out : Fin 13 → Fin R) : List (Fin 8) → Script R 10
  | [] => .skip
  | k :: ks =>
    .seq (putC tmp ((3 + k.val : ℕ) : ℝ))
      (.branch (.equal rtag tmp)
        (putC (out (Fin.natAdd 5 k)) 1)
        (boundBranch rtag tmp out ks))

def unpackOne (rx ry rtag tmp : Fin R) (out : Fin 13 → Fin R) : Script R 10 :=
  let copyFin : Script R 10 :=
    .seq (copyR rx (out 0)) (.seq (copyR ry (out 1)) (putC (out 4) 1))
  let b2 : Script R 10 :=
    .seq (putC tmp (2 : ℝ))
      (.branch (.equal rtag tmp)
        (.seq copyFin (putC (out 3) (-1)))
        (boundBranch rtag tmp out (List.finRange 8)))
  let b1 : Script R 10 :=
    .seq (putC tmp (1 : ℝ))
      (.branch (.equal rtag tmp)
        (.seq copyFin (putC (out 2) 1))
        b2)
  let b0 : Script R 10 :=
    .seq (putC tmp (0 : ℝ))
      (.branch (.equal rtag tmp)
        (.seq copyFin (putC (out 3) 1))
        b1)
  .seq (zeroSlots out (List.finRange 13)) b0

private theorem boundBranch_exec (rtag tmp : Fin R) (out : Fin 13 → Fin R)
    (hinj : Function.Injective out) (htmp : ∀ j, out j ≠ tmp) (hrtag : rtag ≠ tmp)
    (ks : List (Fin 8)) (b : Tie.Boundary) (s : Store R 10)
    (hTag : s.reg rtag = .scalar (Tag.boundary b).code) :
    ∃ t, (boundBranch rtag tmp out ks).exec s = some t ∧ t.heap = s.heap ∧
      (∀ r, r ≠ tmp → (∀ j, out j ≠ r) → t.reg r = s.reg r) ∧
      (∀ j : Fin 13, t.reg (out j) =
        if ∃ k ∈ ks, k = boundaryIdx b ∧ j = Fin.natAdd 5 k then .scalar 1
        else s.reg (out j)) := by
  induction ks generalizing s with
  | nil => exact ⟨s, rfl, rfl, fun _ _ _ => rfl, fun _ => by simp⟩
  | cons k ks ih =>
    let s1 := s.put tmp (.scalar ((3 + k.val : ℕ) : ℝ))
    have htag1 : s1.reg rtag = .scalar (Tag.boundary b).code := by
      simp [s1, Store.put, Function.update_of_ne hrtag, hTag]
    have htmp1 : s1.reg tmp = .scalar ((3 + k.val : ℕ) : ℝ) := by simp [s1, Store.put]
    by_cases hkb : k = boundaryIdx b
    · subst hkb
      have heq : s1.reg rtag = s1.reg tmp := by rw [htag1, htmp1]; simp [Tag.code]
      let j0 : Fin 13 := Fin.natAdd 5 (boundaryIdx b)
      let t := s1.put (out j0) (.scalar 1)
      refine ⟨t, ?_, rfl, ?_, ?_⟩
      · rw [boundBranch, Script.exec, putC_exec, Option.bind_some, branch_eq_true heq, putC_exec]
      · intro r hr hout
        have h1 : r ≠ out j0 := fun e => hout j0 e.symm
        simp [t, s1, Store.put, Function.update_of_ne h1, Function.update_of_ne hr]
      · intro j
        by_cases hj : j = j0
        · subst hj
          have hex : ∃ k ∈ boundaryIdx b :: ks, k = boundaryIdx b ∧ j0 = Fin.natAdd 5 k :=
            ⟨boundaryIdx b, List.mem_cons_self, rfl, rfl⟩
          simp only [ite_eq_left hex]
          simp [t, Store.put]
        · have hno : ¬ ∃ k ∈ boundaryIdx b :: ks, k = boundaryIdx b ∧ j = Fin.natAdd 5 k := by
            rintro ⟨k, _, rfl, rfl⟩; exact hj rfl
          have hne : out j ≠ out j0 := fun e => hj (hinj e)
          simp only [ite_eq_right hno]
          simp [t, s1, Store.put, Function.update_of_ne hne, Function.update_of_ne (htmp j)]
    · have hne_val : (Tag.boundary b).code ≠ 3 + k.val := by
        simp only [Tag.code]; intro eq; apply hkb; apply Fin.ext; omega
      have hne_reg : s1.reg rtag ≠ s1.reg tmp := by
        rw [htag1, htmp1]; intro eq
        exact hne_val (Nat.cast_injective (by simpa using Word.scalar.inj eq))
      obtain ⟨t, ht, hheap, hkeep, hout⟩ := ih s1 htag1
      refine ⟨t, ?_, hheap, ?_, ?_⟩
      · rw [boundBranch, Script.exec, putC_exec, Option.bind_some, branch_eq_false hne_reg, ht]
      · intro r hr hnotout
        exact (hkeep r hr hnotout).trans (Function.update_of_ne hr ..)
      · intro j
        rw [hout j]
        have hiff : (∃ k' ∈ ks, k' = boundaryIdx b ∧ j = Fin.natAdd 5 k') ↔
            (∃ k' ∈ k :: ks, k' = boundaryIdx b ∧ j = Fin.natAdd 5 k') := by
          constructor
          · rintro ⟨k', hk', h1, h2⟩; exact ⟨k', List.mem_cons_of_mem _ hk', h1, h2⟩
          · rintro ⟨k', hk', h1, h2⟩
            rcases List.mem_cons.mp hk' with rfl | hk''
            · exact (hkb h1).elim
            · exact ⟨k', hk'', h1, h2⟩
        simp only [hiff, s1, Store.put, Function.update_of_ne (htmp j)]

private theorem copyFin_exec (rx ry : Fin R) (out : Fin 13 → Fin R) (hry0 : out 0 ≠ ry)
    (s : Store R 10) :
    (Script.seq (copyR rx (out 0)) (.seq (copyR ry (out 1)) (putC (out 4) 1))).exec s =
      some (((s.put (out 0) (s.reg rx)).put (out 1) (s.reg ry)).put (out 4) (.scalar 1)) := by
  simp only [Script.exec, copyR_exec, putC_exec, Option.bind_some, Store.put,
    Function.update_of_ne hry0.symm]

private theorem eval_fin_slots (out : Fin 13 → Fin R) (hinj : Function.Injective out)
    (_htmp : ∀ j, out j ≠ tmp) (s0 : Store R 10) (hzero : ∀ j, s0.reg (out j) = .scalar 0)
    (px py : ℝ) (tag : Tag) (hfin : tag.isFinite = true)
    (slotK : Fin 13) (valK : ℝ)
    (hK : (slotK = 2 ∧ valK = 1 ∧ tag = .right) ∨
          (slotK = 3 ∧ valK = 1 ∧ tag = .left) ∨
          (slotK = 3 ∧ valK = -1 ∧ tag = .demoted))
    (s : Store R 10) (hs : ∀ j, s.reg (out j) = s0.reg (out j)) :
    let t := (((s.put (out 0) (.scalar px)).put (out 1) (.scalar py)).put (out 4) (.scalar 1)).put (out slotK) (.scalar valK)
    ∀ j : Fin 13, t.reg (out j) = .scalar (unpackVec ⟨(px, py), tag⟩ j) := by
  intro t j
  have hne (a b : Fin 13) (h : a ≠ b) : out a ≠ out b := fun e => h (hinj e)
  have hz : ∀ a, s.reg (out a) = .scalar 0 := fun a => (hs a).trans (hzero a)
  rcases hK with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals
    by_cases h0 : j = 0
    · subst h0; simp [t, Store.put, hne, unpackVec_0, hfin]
    by_cases h1 : j = 1
    · subst h1; simp [t, Store.put, hne, unpackVec_1, hfin]
    by_cases h2 : j = 2
    · subst h2; simp [t, Store.put, hne, hz, unpackVec_2, Tag.sideVal]
    by_cases h3 : j = 3
    · subst h3; simp [t, Store.put, hne, hz, unpackVec_3, Tag.scoreVal]
    by_cases h4 : j = 4
    · subst h4; simp [t, Store.put, hne, unpackVec_4, Tag.finVal, Tag.isFinite]
    have hge : 5 ≤ j.val := by
      have := j.isLt
      have : j.val ≠ 0 := fun e => h0 (Fin.ext e)
      have : j.val ≠ 1 := fun e => h1 (Fin.ext e)
      have : j.val ≠ 2 := fun e => h2 (Fin.ext e)
      have : j.val ≠ 3 := fun e => h3 (Fin.ext e)
      have : j.val ≠ 4 := fun e => h4 (Fin.ext e)
      omega
    let b : Fin 8 := ⟨j.val - 5, by have := j.isLt; omega⟩
    have hj : j = Fin.natAdd 5 b := Fin.ext (by simp [b]; omega)
    have hne0 : out j ≠ out 0 := hne _ _ h0
    have hne1 : out j ≠ out 1 := hne _ _ h1
    have hne2 : out j ≠ out 2 := hne _ _ h2
    have hne3 : out j ≠ out 3 := hne _ _ h3
    have hne4 : out j ≠ out 4 := hne _ _ h4
    rw [hj, unpackVec_bound]
    simp only [t, Store.put, ← hj, Function.update_of_ne hne2, Function.update_of_ne hne3,
      Function.update_of_ne hne4, Function.update_of_ne hne1, Function.update_of_ne hne0, hz,
      Tag.boundVal, reduceCtorEq, ↓reduceIte]

theorem unpackOne_exec (rx ry rtag tmp : Fin R) (out : Fin 13 → Fin R)
    (hinj : Function.Injective out)
    (htmp : ∀ j, out j ≠ tmp) (hrx : ∀ j, out j ≠ rx) (hry : ∀ j, out j ≠ ry)
    (hrtag : ∀ j, out j ≠ rtag) (hrxTmp : rx ≠ tmp) (hryTmp : ry ≠ tmp) (htagTmp : rtag ≠ tmp)
    (p : TaggedPoint) (s : Store R 10)
    (hx : s.reg rx = .scalar p.pt.1) (hy : s.reg ry = .scalar p.pt.2)
    (htag : s.reg rtag = .scalar (p.tag.code : ℝ)) :
    ∃ t, (unpackOne rx ry rtag tmp out).exec s = some t ∧ t.heap = s.heap ∧
      (∀ r, r ≠ tmp → (∀ j, out j ≠ r) → t.reg r = s.reg r) ∧
      (∀ j : Fin 13, t.reg (out j) = .scalar (unpackVec p j)) := by
  obtain ⟨s0, hs0, hheap0, hkeep0, hzero0⟩ := zeroSlots_exec out (List.finRange 13) s
  have hx0 : s0.reg rx = .scalar p.pt.1 := (hkeep0 rx (fun j _ => hrx j)).trans hx
  have hy0 : s0.reg ry = .scalar p.pt.2 := (hkeep0 ry (fun j _ => hry j)).trans hy
  have htag0 : s0.reg rtag = .scalar (p.tag.code : ℝ) := (hkeep0 rtag (fun j _ => hrtag j)).trans htag
  have hzero : ∀ j : Fin 13, s0.reg (out j) = .scalar 0 := fun j => hzero0 j (List.mem_finRange j)
  rcases p with ⟨⟨px, py⟩, tag⟩
  cases tag with
  | left =>
    let s1 := s0.put tmp (.scalar (0 : ℝ))
    have hcmp : s1.reg rtag = s1.reg tmp := by
      simp [s1, Store.put, Function.update_of_ne htagTmp, htag0, Tag.code]
    have hrx1 : s1.reg rx = .scalar px := by simp [s1, Store.put, Function.update_of_ne hrxTmp, hx0]
    have hry1 : s1.reg ry = .scalar py := by simp [s1, Store.put, Function.update_of_ne hryTmp, hy0]
    let t := (((s1.put (out 0) (.scalar px)).put (out 1) (.scalar py)).put (out 4) (.scalar 1)).put (out 3) (.scalar 1)
    refine ⟨t, ?_, hheap0, ?_, eval_fin_slots out hinj htmp s0 hzero px py .left rfl 3 1 (.inr (.inl ⟨rfl, rfl, rfl⟩)) s1 (fun j => by simp [s1, Store.put, Function.update_of_ne (htmp j)])⟩
    · rw [unpackOne, Script.exec, hs0, Option.bind_some, Script.exec, putC_exec, Option.bind_some,
        branch_eq_true hcmp, Script.exec, copyFin_exec rx ry out (hry 0), Option.bind_some,
        putC_exec, hrx1, hry1]
    · intro r hr hnotout
      have h0 : r ≠ out 0 := fun e => hnotout 0 e.symm
      have h1 : r ≠ out 1 := fun e => hnotout 1 e.symm
      have h3 : r ≠ out 3 := fun e => hnotout 3 e.symm
      have h4 : r ≠ out 4 := fun e => hnotout 4 e.symm
      simpa [t, s1, Store.put, Function.update_of_ne h3, Function.update_of_ne h4,
        Function.update_of_ne h1, Function.update_of_ne h0, Function.update_of_ne hr] using
        hkeep0 r (fun j _ => hnotout j)
  | right =>
    let s1 := s0.put tmp (.scalar (0 : ℝ))
    have hcmp0 : s1.reg rtag ≠ s1.reg tmp := by
      simp [s1, Store.put, Function.update_of_ne htagTmp, htag0, Tag.code]
    let s2 := s1.put tmp (.scalar (1 : ℝ))
    have hcmp1 : s2.reg rtag = s2.reg tmp := by
      simp [s2, s1, Store.put, Function.update_of_ne htagTmp, htag0, Tag.code]
    have hrx2 : s2.reg rx = .scalar px := by simp [s2, s1, Store.put, Function.update_of_ne hrxTmp, hx0]
    have hry2 : s2.reg ry = .scalar py := by simp [s2, s1, Store.put, Function.update_of_ne hryTmp, hy0]
    let t := (((s2.put (out 0) (.scalar px)).put (out 1) (.scalar py)).put (out 4) (.scalar 1)).put (out 2) (.scalar 1)
    refine ⟨t, ?_, hheap0, ?_, eval_fin_slots out hinj htmp s0 hzero px py .right rfl 2 1 (.inl ⟨rfl, rfl, rfl⟩) s2 (fun j => by simp [s2, s1, Store.put, Function.update_of_ne (htmp j)])⟩
    · rw [unpackOne, Script.exec, hs0, Option.bind_some, Script.exec, putC_exec, Option.bind_some,
        branch_eq_false hcmp0, Script.exec, putC_exec, Option.bind_some, branch_eq_true hcmp1,
        Script.exec, copyFin_exec rx ry out (hry 0), Option.bind_some, putC_exec, hrx2, hry2]
    · intro r hr hnotout
      have h0 : r ≠ out 0 := fun e => hnotout 0 e.symm
      have h1 : r ≠ out 1 := fun e => hnotout 1 e.symm
      have h2 : r ≠ out 2 := fun e => hnotout 2 e.symm
      have h4 : r ≠ out 4 := fun e => hnotout 4 e.symm
      simpa [t, s2, s1, Store.put, Function.update_of_ne h2, Function.update_of_ne h4,
        Function.update_of_ne h1, Function.update_of_ne h0, Function.update_of_ne hr] using
        hkeep0 r (fun j _ => hnotout j)
  | demoted =>
    let s1 := s0.put tmp (.scalar (0 : ℝ))
    have hcmp0 : s1.reg rtag ≠ s1.reg tmp := by
      simp [s1, Store.put, Function.update_of_ne htagTmp, htag0, Tag.code]
    let s2 := s1.put tmp (.scalar (1 : ℝ))
    have hcmp1 : s2.reg rtag ≠ s2.reg tmp := by
      simp [s2, s1, Store.put, Function.update_of_ne htagTmp, htag0, Tag.code]
    let s3 := s2.put tmp (.scalar (2 : ℝ))
    have hcmp2 : s3.reg rtag = s3.reg tmp := by
      simp [s3, s2, s1, Store.put, Function.update_of_ne htagTmp, htag0, Tag.code]
    have hrx3 : s3.reg rx = .scalar px := by simp [s3, s2, s1, Store.put, Function.update_of_ne hrxTmp, hx0]
    have hry3 : s3.reg ry = .scalar py := by simp [s3, s2, s1, Store.put, Function.update_of_ne hryTmp, hy0]
    let t := (((s3.put (out 0) (.scalar px)).put (out 1) (.scalar py)).put (out 4) (.scalar 1)).put (out 3) (.scalar (-1))
    refine ⟨t, ?_, hheap0, ?_, eval_fin_slots out hinj htmp s0 hzero px py .demoted rfl 3 (-1) (.inr (.inr ⟨rfl, rfl, rfl⟩)) s3 (fun j => by simp [s3, s2, s1, Store.put, Function.update_of_ne (htmp j)])⟩
    · rw [unpackOne, Script.exec, hs0, Option.bind_some, Script.exec, putC_exec, Option.bind_some,
        branch_eq_false hcmp0, Script.exec, putC_exec, Option.bind_some, branch_eq_false hcmp1,
        Script.exec, putC_exec, Option.bind_some, branch_eq_true hcmp2,
        Script.exec, copyFin_exec rx ry out (hry 0), Option.bind_some, putC_exec, hrx3, hry3]
    · intro r hr hnotout
      have h0 : r ≠ out 0 := fun e => hnotout 0 e.symm
      have h1 : r ≠ out 1 := fun e => hnotout 1 e.symm
      have h3 : r ≠ out 3 := fun e => hnotout 3 e.symm
      have h4 : r ≠ out 4 := fun e => hnotout 4 e.symm
      simpa [t, s3, s2, s1, Store.put, Function.update_of_ne h3, Function.update_of_ne h4,
        Function.update_of_ne h1, Function.update_of_ne h0, Function.update_of_ne hr] using
        hkeep0 r (fun j _ => hnotout j)
  | boundary b =>
    have hcode_ge : 3 ≤ (Tag.boundary b).code := by simp [Tag.code]
    let s1 := s0.put tmp (.scalar (0 : ℝ))
    have hcmp0 : s1.reg rtag ≠ s1.reg tmp := by
      simp [s1, Store.put, Function.update_of_ne htagTmp, htag0]
      intro h; exact absurd (Nat.cast_eq_zero.mp h) (by omega)
    let s2 := s1.put tmp (.scalar (1 : ℝ))
    have hcmp1 : s2.reg rtag ≠ s2.reg tmp := by
      simp [s2, s1, Store.put, Function.update_of_ne htagTmp, htag0]
      intro h; have : (Tag.boundary b).code = 1 := by exact_mod_cast h
      omega
    let s3 := s2.put tmp (.scalar (2 : ℝ))
    have hcmp2 : s3.reg rtag ≠ s3.reg tmp := by
      simp [s3, s2, s1, Store.put, Function.update_of_ne htagTmp, htag0]
      intro h; have : (Tag.boundary b).code = 2 := by exact_mod_cast h
      omega
    have htag3 : s3.reg rtag = .scalar (Tag.boundary b).code := by
      simp [s3, s2, s1, Store.put, Function.update_of_ne htagTmp, htag0]
    obtain ⟨t, ht, hheap, hkeep, hout⟩ :=
      boundBranch_exec rtag tmp out hinj htmp htagTmp (List.finRange 8) b s3 htag3
    refine ⟨t, ?_, hheap.trans hheap0, ?_, ?_⟩
    · rw [unpackOne, Script.exec, hs0, Option.bind_some, Script.exec, putC_exec, Option.bind_some,
        branch_eq_false hcmp0, Script.exec, putC_exec, Option.bind_some, branch_eq_false hcmp1,
        Script.exec, putC_exec, Option.bind_some, branch_eq_false hcmp2, ht]
    · intro r hr hnotout
      exact (hkeep r hr hnotout).trans (by
        simp [s3, s2, s1, Store.put, Function.update_of_ne hr, hkeep0 r (fun j _ => hnotout j)])
    · intro j
      rw [hout j]
      have hs3j : s3.reg (out j) = .scalar 0 := by
        simp [s3, s2, s1, Store.put, Function.update_of_ne (htmp j), hzero j]
      rw [hs3j]
      by_cases hmatch : j = Fin.natAdd 5 (boundaryIdx b)
      · subst hmatch
        have hex : ∃ k ∈ List.finRange 8, k = boundaryIdx b ∧
            Fin.natAdd 5 (boundaryIdx b) = Fin.natAdd 5 k :=
          ⟨boundaryIdx b, List.mem_finRange _, rfl, rfl⟩
        simp only [ite_eq_left hex]
        rw [unpackVec_bound]; simp [Tag.boundVal]
      · have hno : ¬ ∃ k ∈ List.finRange 8, k = boundaryIdx b ∧ j = Fin.natAdd 5 k := by
          rintro ⟨k, _, rfl, rfl⟩; exact hmatch rfl
        simp only [ite_eq_right hno]
        by_cases h0 : j = 0
        · subst h0; rw [unpackVec_0]; rfl
        by_cases h1 : j = 1
        · subst h1; rw [unpackVec_1]; rfl
        by_cases h2 : j = 2
        · subst h2; rw [unpackVec_2]; rfl
        by_cases h3 : j = 3
        · subst h3; rw [unpackVec_3]; rfl
        by_cases h4 : j = 4
        · subst h4; rw [unpackVec_4]; rfl
        have hge : 5 ≤ j.val := by
          have : j.val ≠ 0 := fun e => h0 (Fin.ext e)
          have : j.val ≠ 1 := fun e => h1 (Fin.ext e)
          have : j.val ≠ 2 := fun e => h2 (Fin.ext e)
          have : j.val ≠ 3 := fun e => h3 (Fin.ext e)
          have : j.val ≠ 4 := fun e => h4 (Fin.ext e)
          omega
        let k : Fin 8 := ⟨j.val - 5, by have := j.isLt; omega⟩
        have hj : j = Fin.natAdd 5 k := Fin.ext (by simp [k]; omega)
        rw [hj, unpackVec_bound]
        have hneB : Tag.boundary b ≠ Tag.boundary (boundaryOfIdx k) := by
          intro hEq; apply hmatch
          have hb := Tag.boundary.inj hEq
          rw [hj]; apply Fin.ext; simp [hb]
        simp [Tag.boundVal, hneB]

end Unpacker

/-! ### Assembling a complete `F = 10` predicate routine from any polynomial -/

abbrev predRegs {k : ℕ} (P : MvPolynomial (Fin k × Bool) ℝ) : ℕ :=
  (3 * k + 2) + Perturb.Fixed.file (predTape P)

def outReg {k : ℕ} {P : MvPolynomial (Fin k × Bool) ℝ} : Fin (predRegs P) :=
  ⟨0, by change 0 < (3 * k + 2) + Perturb.Fixed.file (predTape P); omega⟩

def argXReg {k : ℕ} {P : MvPolynomial (Fin k × Bool) ℝ} (i : Fin k) : Fin (predRegs P) :=
  ⟨1 + 3 * i.val, by change 1 + 3 * i.val < (3 * k + 2) + Perturb.Fixed.file (predTape P); have hi := i.isLt; omega⟩

def argYReg {k : ℕ} {P : MvPolynomial (Fin k × Bool) ℝ} (i : Fin k) : Fin (predRegs P) :=
  ⟨2 + 3 * i.val, by change 2 + 3 * i.val < (3 * k + 2) + Perturb.Fixed.file (predTape P); have hi := i.isLt; omega⟩

def argTagReg {k : ℕ} {P : MvPolynomial (Fin k × Bool) ℝ} (i : Fin k) : Fin (predRegs P) :=
  ⟨3 + 3 * i.val, by change 3 + 3 * i.val < (3 * k + 2) + Perturb.Fixed.file (predTape P); have hi := i.isLt; omega⟩

def tmpReg {k : ℕ} {P : MvPolynomial (Fin k × Bool) ℝ} : Fin (predRegs P) :=
  ⟨3 * k + 1, by change 3 * k + 1 < (3 * k + 2) + Perturb.Fixed.file (predTape P); omega⟩

def bankEmbed {k : ℕ} (P : MvPolynomial (Fin k × Bool) ℝ) :
    Fin (Perturb.Fixed.file (predTape P)) ↪ Fin (predRegs P) :=
  ⟨fun r => Fin.natAdd (3 * k + 2) r, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩

private theorem bankEmbed_val {k : ℕ} (P : MvPolynomial (Fin k × Bool) ℝ)
    (r : Fin (Perturb.Fixed.file (predTape P))) :
    (bankEmbed P r).val = 3 * k + 2 + r.val := rfl

def predInputSlot {k : ℕ} (P : MvPolynomial (Fin k × Bool) ℝ)
    (i : Fin k) (j : Fin 13) : Fin (predRegs P) :=
  bankEmbed P (Perturb.Sparse.Physical.ScalarBank.input (predTape P).length
    (Perturb.Fixed.program (predTape P)).cap ⟨13 * i.val + j.val, by omega⟩)

def unpackAll {k : ℕ} (P : MvPolynomial (Fin k × Bool) ℝ) :
    List (Fin k) → Script (predRegs P) 10
  | [] => .skip
  | i :: is =>
    .seq (unpackOne (argXReg i) (argYReg i) (argTagReg i) tmpReg (predInputSlot P i))
      (unpackAll P is)

private theorem outReg_val {k : ℕ} {P : MvPolynomial (Fin k × Bool) ℝ} :
    (outReg (P := P)).val = 0 := rfl
private theorem argXReg_val {k : ℕ} {P : MvPolynomial (Fin k × Bool) ℝ} (i : Fin k) :
    (argXReg (P := P) i).val = 1 + 3 * i.val := rfl
private theorem argYReg_val {k : ℕ} {P : MvPolynomial (Fin k × Bool) ℝ} (i : Fin k) :
    (argYReg (P := P) i).val = 2 + 3 * i.val := rfl
private theorem argTagReg_val {k : ℕ} {P : MvPolynomial (Fin k × Bool) ℝ} (i : Fin k) :
    (argTagReg (P := P) i).val = 3 + 3 * i.val := rfl
private theorem tmpReg_val {k : ℕ} {P : MvPolynomial (Fin k × Bool) ℝ} :
    (tmpReg (P := P)).val = 3 * k + 1 := rfl
private theorem unpackAll_nil {k : ℕ} (P : MvPolynomial (Fin k × Bool) ℝ) :
    unpackAll P [] = .skip := rfl
private theorem unpackAll_cons {k : ℕ} (P : MvPolynomial (Fin k × Bool) ℝ)
    (i : Fin k) (is : List (Fin k)) :
    unpackAll P (i :: is) =
      .seq (unpackOne (argXReg i) (argYReg i) (argTagReg i) tmpReg (predInputSlot P i))
        (unpackAll P is) := rfl

private theorem predInputSlot_gt {k : ℕ} (P : MvPolynomial (Fin k × Bool) ℝ)
    (i : Fin k) (j : Fin 13) : 3 * k + 2 ≤ (predInputSlot P i j).val := by
  change 3 * k + 2 ≤ 3 * k + 2 + (Perturb.Sparse.Physical.ScalarBank.input (predTape P).length (Perturb.Fixed.program (predTape P)).cap ⟨13 * i.val + j.val, by omega⟩).val
  omega

private theorem predInputSlot_inj {k : ℕ} (P : MvPolynomial (Fin k × Bool) ℝ)
    {i₁ i₂ : Fin k} {j₁ j₂ : Fin 13}
    (h : predInputSlot P i₁ j₁ = predInputSlot P i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have h1 := (bankEmbed P).injective h
  have h2 := congrArg Fin.val h1
  simp only [Perturb.Sparse.Physical.ScalarBank.input, Fin.val_natAdd, Fin.val_castAdd] at h2
  have hj1 := j₁.isLt; have hj2 := j₂.isLt
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

def ArgsLoaded {R k : ℕ} (hR : 3 * k + 1 ≤ R) (args : Fin k → TaggedPoint)
    (s : Store R 10) : Prop :=
  ∀ i : Fin k,
    s.reg ⟨1 + 3 * i.val, by omega⟩ = .scalar (args i).pt.1 ∧
    s.reg ⟨2 + 3 * i.val, by omega⟩ = .scalar (args i).pt.2 ∧
    s.reg ⟨3 + 3 * i.val, by omega⟩ = .scalar ((args i).tag.code : ℝ)

private theorem unpackAll_exec {k : ℕ} (P : MvPolynomial (Fin k × Bool) ℝ)
    (is : List (Fin k)) (hnd : is.Nodup) (args : Fin k → TaggedPoint)
    (s : Store (predRegs P) 10) (hargs : ArgsLoaded (by change 3 * k + 1 ≤ (3 * k + 2) + Perturb.Fixed.file (predTape P); omega) args s) :
    ∃ t, (unpackAll P is).exec s = some t ∧ t.heap = s.heap ∧
      (∀ r : Fin (predRegs P), r ≠ tmpReg → (∀ i ∈ is, ∀ j, predInputSlot P i j ≠ r) → t.reg r = s.reg r) ∧
      (∀ i ∈ is, ∀ j : Fin 13, t.reg (predInputSlot P i j) = .scalar (unpackVec (args i) j)) := by
  induction is generalizing s with
  | nil => exact ⟨s, rfl, rfl, fun _ _ _ => rfl, by simp⟩
  | cons i is ih =>
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hslotInj : Function.Injective (predInputSlot P i) := fun _ _ h => (predInputSlot_inj P h).2
    have hgt : ∀ j, 3 * k + 2 ≤ (predInputSlot P i j).val := predInputSlot_gt P i
    obtain ⟨s1, hs1, hheap1, hkeep1, hout1⟩ := unpackOne_exec
      (argXReg i) (argYReg i) (argTagReg i) tmpReg (predInputSlot P i)
      hslotInj
      (fun j h => by have := hgt j; have := congrArg Fin.val h; rw [tmpReg_val] at this; omega)
      (fun j h => by have := hgt j; have := congrArg Fin.val h; rw [argXReg_val] at this; omega)
      (fun j h => by have := hgt j; have := congrArg Fin.val h; rw [argYReg_val] at this; omega)
      (fun j h => by have := hgt j; have := congrArg Fin.val h; rw [argTagReg_val] at this; omega)
      (fun h => by have := congrArg Fin.val h; rw [argXReg_val, tmpReg_val] at this; omega)
      (fun h => by have := congrArg Fin.val h; rw [argYReg_val, tmpReg_val] at this; omega)
      (fun h => by have := congrArg Fin.val h; rw [argTagReg_val, tmpReg_val] at this; omega)
      (args i) s (hargs i).1 (hargs i).2.1 (hargs i).2.2
    have hkeepLow1 : ∀ r : Fin (predRegs P), r.val ≤ 3 * k → s1.reg r = s.reg r := by
      intro r hr
      exact hkeep1 r (fun h => by have := congrArg Fin.val h; rw [tmpReg_val] at this; omega)
        (fun j h => by have := hgt j; have := congrArg Fin.val h; omega)
    have hargs1 : ArgsLoaded (by change 3 * k + 1 ≤ (3 * k + 2) + Perturb.Fixed.file (predTape P); omega) args s1 := fun m =>
      ⟨(hkeepLow1 (argXReg m) (by rw [argXReg_val]; have hm := m.isLt; omega)).trans (hargs m).1,
       (hkeepLow1 (argYReg m) (by rw [argYReg_val]; have hm := m.isLt; omega)).trans (hargs m).2.1,
       (hkeepLow1 (argTagReg m) (by rw [argTagReg_val]; have hm := m.isLt; omega)).trans (hargs m).2.2⟩
    obtain ⟨t, ht, hheap2, hkeep2, hout2⟩ := ih hnd' s1 hargs1
    refine ⟨t, by rw [unpackAll_cons]; simp [Script.exec, hs1, ht], hheap2.trans hheap1, ?_, ?_⟩
    · intro r hr hnotSlot
      exact (hkeep2 r hr (fun m hm => hnotSlot m (List.mem_cons_of_mem _ hm))).trans
        (hkeep1 r hr (hnotSlot i List.mem_cons_self))
    · intro m hm j
      rcases List.mem_cons.mp hm with hmi | hm'
      · subst m
        have hnt : predInputSlot P i j ≠ tmpReg := fun h => by
          have := hgt j; have := congrArg Fin.val h; rw [tmpReg_val] at this; omega
        have hns : ∀ a ∈ is, ∀ j', predInputSlot P a j' ≠ predInputSlot P i j :=
          fun a ha j' h => hnot ((predInputSlot_inj P h).1 ▸ ha)
        exact (hkeep2 (predInputSlot P i j) hnt hns).trans (hout1 j)
      · exact hout2 m hm' j

def predRoutine {k : ℕ} (P : MvPolynomial (Fin k × Bool) ℝ) : Routine (predRegs P) 10 :=
  let bankRes : Fin (predRegs P) :=
    bankEmbed P (Perturb.Sparse.Physical.ScalarBank.slot (13 * k)
      (Perturb.Fixed.program (predTape P)).cap
      (Perturb.Sparse.Physical.tmp (predTape P).length 1))
  Routine.seq tmpReg ((unpackAll P (List.finRange k)).code tmpReg)
    (Routine.seq tmpReg
      (RegisterMap.program ((Perturb.Fixed.program (predTape P)).routine 10) (bankEmbed P))
      ((Assignment.copy bankRes outReg).routine 10))

def predClock {k : ℕ} (P : MvPolynomial (Fin k × Bool) ℝ) : ℕ :=
  (unpackAll P (List.finRange k)).cost + 1 + ((Perturb.Fixed.program (predTape P)).clock + 1 + 1)

theorem predRoutine_runs {k : ℕ} (P : MvPolynomial (Fin k × Bool) ℝ)
    (args : Fin k → TaggedPoint) (s : Store (predRegs P) 10)
    (hargs : ArgsLoaded (by change 3 * k + 1 ≤ (3 * k + 2) + Perturb.Fixed.file (predTape P); omega) args s) :
    ∃ t, (predRoutine P).Runs s t (predClock P) s.size ∧
      t.heap = s.heap ∧
      (∀ r : Fin (predRegs P), 1 ≤ r.val → r.val ≤ 3 * k → t.reg r = s.reg r) ∧
      t.reg outReg = .scalar (encode (decidePred P args)) := by
  obtain ⟨u, hu, hheapU, hkeepU, houtU⟩ :=
    unpackAll_exec P (List.finRange k) (List.nodup_finRange k) args s hargs
  have hstep1 := ((unpackAll P (List.finRange k)).sound tmpReg hu).1
  let baseU : Store (Perturb.Fixed.file (predTape P)) 10 := RegisterMap.gather (bankEmbed P) u
  have htyped : Perturb.Sparse.Physical.ScalarBank.Typed (packArgs args) baseU := by
    intro idx
    let i : Fin k := ⟨idx.val / 13, Nat.div_lt_of_lt_mul (by omega)⟩
    let j : Fin 13 := ⟨idx.val % 13, Nat.mod_lt _ (by decide)⟩
    have hidx : idx = ⟨13 * i.val + j.val, by omega⟩ := Fin.ext (by simp [i, j]; omega)
    have hval := houtU i (List.mem_finRange i) j
    simpa [baseU, RegisterMap.gather, predInputSlot, hidx, packArgs_slot] using hval
  obtain ⟨baseV, hrunV, hheapV, _, hansV⟩ :=
    Perturb.Fixed.run (predTape P) (packArgs args) baseU htyped
  have hstep2 := RegisterMap.runs ((Perturb.Fixed.program (predTape P)).routine 10) (bankEmbed P) u.reg hrunV
  rw [RegisterMap.store_gather] at hstep2
  let v := RegisterMap.store (bankEmbed P) u.reg baseV
  let bankRes : Fin (predRegs P) :=
    bankEmbed P (Perturb.Sparse.Physical.ScalarBank.slot (13 * k)
      (Perturb.Fixed.program (predTape P)).cap
      (Perturb.Sparse.Physical.tmp (predTape P).length 1))
  have hvRes : v.reg bankRes = .scalar (encode (decidePred P args)) := by
    simpa [v, RegisterMap.store, bankRes, decidePred] using hansV
  let t := v.put outReg (v.reg bankRes)
  have hstep3 : ((Assignment.copy bankRes outReg).routine 10).Runs v t 1 v.size :=
    Assignment.runs (by simp [Assignment.eval, t])
  have hheapV' : v.heap = s.heap := hheapV.trans hheapU
  have hszU : u.size = s.size := congrArg (fun h => h.keys.card) hheapU
  have hszV : v.size = s.size := congrArg (fun h => h.keys.card) hheapV'
  have hszBU : baseU.size = s.size := hszU
  have hwhole := Routine.seq_runs tmpReg hstep1 (Routine.seq_runs tmpReg hstep2 hstep3)
  refine ⟨t, by simpa only [predRoutine, predClock, hszBU, hszV, max_self] using hwhole,
    hheapV', ?_, by simp [t, Store.put, hvRes]⟩
  intro r hr1 hr2
  have hneOut : r ≠ outReg := fun h => by have := congrArg Fin.val h; rw [outReg_val] at this; omega
  have hneBank : ∀ j, bankEmbed P j ≠ r := fun j h => by
    have := congrArg Fin.val h; rw [bankEmbed_val] at this; omega
  have hneTmp : r ≠ tmpReg := fun h => by have := congrArg Fin.val h; rw [tmpReg_val] at this; omega
  have hneSlot : ∀ i ∈ List.finRange k, ∀ j, predInputSlot P i j ≠ r := fun i _ j h => by
    have := predInputSlot_gt P i j; have := congrArg Fin.val h; omega
  calc t.reg r = v.reg r := Function.update_of_ne hneOut ..
    _ = u.reg r := RegisterMap.outside (bankEmbed P) u.reg baseV.reg hneBank
    _ = s.reg r := hkeepU r hneTmp hneSlot

/-! ### Record-loading helpers at `F = 10` -/

def loadDirectPoint {R : ℕ} (rPtr rx ry rtag : Fin R) : Script R 10 :=
  .seq (readF rPtr 0 rx) (.seq (readF rPtr 1 ry) (readF rPtr 2 rtag))

def loadIndirPoint {R : ℕ} (rPtr rBase rx ry rtag : Fin R) : Script R 10 :=
  .seq (readF rPtr 0 rBase)
    (.seq (readF rBase 0 rx) (.seq (readF rBase 1 ry) (readF rPtr 2 rtag)))

theorem loadDirectPoint_exec {R : ℕ} (rPtr rx ry rtag : Fin R)
    (h1 : rPtr ≠ rx) (h2 : rPtr ≠ ry) (h3 : rx ≠ ry) (h4 : rx ≠ rtag) (h5 : ry ≠ rtag)
    (s : Store R 10) {a : ℕ} {row : Fin 10 → Word} {p : TaggedPoint}
    (hptr : s.reg rPtr = .ptr a) (hlk : s.heap.lookup a = some row)
    (hx : row 0 = .scalar p.pt.1) (hy : row 1 = .scalar p.pt.2)
    (htag : row 2 = .scalar (p.tag.code : ℝ)) :
    ∃ t, (loadDirectPoint rPtr rx ry rtag).exec s = some t ∧ t.heap = s.heap ∧
      t.reg rx = .scalar p.pt.1 ∧ t.reg ry = .scalar p.pt.2 ∧
      t.reg rtag = .scalar (p.tag.code : ℝ) ∧
      (∀ r, r ≠ rx → r ≠ ry → r ≠ rtag → t.reg r = s.reg r) := by
  let s1 := s.put rx (.scalar p.pt.1)
  let s2 := s1.put ry (.scalar p.pt.2)
  let t := s2.put rtag (.scalar (p.tag.code : ℝ))
  refine ⟨t, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · simp [loadDirectPoint, readF, Script.exec, Atom.exec, hptr, hlk, hx, hy, htag,
      s1, s2, t, Store.put, Function.update_of_ne h1, Function.update_of_ne h2]
  · simp [t, s2, s1, Store.put, Function.update_of_ne h4, Function.update_of_ne h3]
  · simp [t, s2, Store.put, Function.update_of_ne h5]
  · simp [t, Store.put]
  · intro r ha hb hc
    simp [t, s2, s1, Store.put, Function.update_of_ne ha, Function.update_of_ne hb,
      Function.update_of_ne hc]

theorem loadIndirPoint_exec {R : ℕ} (rPtr rBase rx ry rtag : Fin R)
    (hPB : rPtr ≠ rBase) (hPX : rPtr ≠ rx) (hPY : rPtr ≠ ry)
    (hBX : rBase ≠ rx) (hXY : rx ≠ ry) (hXT : rx ≠ rtag) (hYT : ry ≠ rtag)
    (s : Store R 10) {a b : ℕ} {row brow : Fin 10 → Word} {p : TaggedPoint}
    (hptr : s.reg rPtr = .ptr a) (hlk : s.heap.lookup a = some row)
    (hbase : row 0 = .ptr b) (htag : row 2 = .scalar (p.tag.code : ℝ))
    (hblk : s.heap.lookup b = some brow)
    (hx : brow 0 = .scalar p.pt.1) (hy : brow 1 = .scalar p.pt.2) :
    ∃ t, (loadIndirPoint rPtr rBase rx ry rtag).exec s = some t ∧ t.heap = s.heap ∧
      t.reg rx = .scalar p.pt.1 ∧ t.reg ry = .scalar p.pt.2 ∧
      t.reg rtag = .scalar (p.tag.code : ℝ) ∧
      (∀ r, r ≠ rBase → r ≠ rx → r ≠ ry → r ≠ rtag → t.reg r = s.reg r) := by
  let s1 := s.put rBase (.ptr b)
  let s2 := s1.put rx (.scalar p.pt.1)
  let s3 := s2.put ry (.scalar p.pt.2)
  let t := s3.put rtag (.scalar (p.tag.code : ℝ))
  refine ⟨t, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · simp [loadIndirPoint, readF, Script.exec, Atom.exec, hptr, hlk, hbase, htag, hblk, hx, hy,
      s1, s2, s3, t, Store.put, Function.update_of_ne hPB, Function.update_of_ne hPX,
      Function.update_of_ne hPY, Function.update_of_ne hBX]
  · simp [t, s3, s2, Store.put, Function.update_of_ne hXT, Function.update_of_ne hXY]
  · simp [t, s3, Store.put, Function.update_of_ne hYT]
  · simp [t, Store.put]
  · intro r ha hb hc hd
    simp [t, s3, s2, s1, Store.put, Function.update_of_ne ha, Function.update_of_ne hb,
      Function.update_of_ne hc, Function.update_of_ne hd]

/-! ### Concrete geometric predicate suite (homogeneous polynomial forms) -/

abbrev vx {k : ℕ} (i : Fin k) : MvPolynomial (Fin k × Bool) ℝ := MvPolynomial.X (i, false)
abbrev vy {k : ℕ} (i : Fin k) : MvPolynomial (Fin k × Bool) ℝ := MvPolynomial.X (i, true)

structure PolyTriple (k : ℕ) where
  x : MvPolynomial (Fin k × Bool) ℝ
  y : MvPolynomial (Fin k × Bool) ℝ
  w : MvPolynomial (Fin k × Bool) ℝ

def ptTriple {k : ℕ} (i : Fin k) : PolyTriple k := ⟨vx i, vy i, 1⟩

def crossT {k : ℕ} (u v : PolyTriple k) : PolyTriple k :=
  ⟨u.y * v.w - u.w * v.y, u.w * v.x - u.x * v.w, u.x * v.y - u.y * v.x⟩

def lineT {k : ℕ} (i j : Fin k) : PolyTriple k := crossT (ptTriple i) (ptTriple j)
def meetT {k : ℕ} (i j l m : Fin k) : PolyTriple k := crossT (lineT i j) (lineT l m)

def homLine (p q : Point) : ℝ × ℝ × ℝ :=
  (p.2 - q.2, q.1 - p.1, p.1 * q.2 - p.2 * q.1)

def homCross (u v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
   u.2.2 * v.1 - u.1 * v.2.2,
   u.1 * v.2.1 - u.2.1 * v.1)

def homMeet (a b c d : Point) : ℝ × ℝ × ℝ :=
  homCross (homLine a b) (homLine c d)

def orientReal (a b c : Point) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

def polyCmpX : MvPolynomial (Fin 2 × Bool) ℝ := vx 0 - vx 1

def polyOrient : MvPolynomial (Fin 3 × Bool) ℝ :=
  (vx 1 - vx 0) * (vy 2 - vy 0) - (vy 1 - vy 0) * (vx 2 - vx 0)

def polyMeetXVsPt : MvPolynomial (Fin 5 × Bool) ℝ :=
  let m := meetT 0 1 2 3
  (m.x - vx 4 * m.w) * m.w

def polyMeetYVsPt : MvPolynomial (Fin 5 × Bool) ℝ :=
  let m := meetT 0 1 2 3
  (m.y - vy 4 * m.w) * m.w

def polyMeetCmpX : MvPolynomial (Fin 8 × Bool) ℝ :=
  let m1 := meetT 0 1 2 3
  let m2 := meetT 4 5 6 7
  ((m1.x * m2.w - m2.x * m1.w) * m1.w) * m2.w

def polyMeetCmpY : MvPolynomial (Fin 8 × Bool) ℝ :=
  let m1 := meetT 0 1 2 3
  let m2 := meetT 4 5 6 7
  ((m1.y * m2.w - m2.y * m1.w) * m1.w) * m2.w

def polySideOfMeet : MvPolynomial (Fin 6 × Bool) ℝ :=
  let m := meetT 2 3 4 5
  ((vx 1 - vx 0) * (m.y - vy 0 * m.w) - (vy 1 - vy 0) * (m.x - vx 0 * m.w)) * m.w

def polyRayShadow : MvPolynomial (Fin 5 × Bool) ℝ :=
  let dx1 := vx 1 - vx 0
  let dx2 := vx 3 - vx 2
  let num1 := vy 0 * dx1 + (vy 1 - vy 0) * (vx 4 - vx 0)
  let num2 := vy 2 * dx2 + (vy 3 - vy 2) * (vx 4 - vx 2)
  ((num1 * dx2 - num2 * dx1) * dx1) * dx2

/-! ### Fast modular geometric evaluation lemmas (zero polynomial expansion) -/

private theorem eval_vx {k : ℕ} (i : Fin k) (pts : Fin k → Point) :
    evalPoly (vx i) pts = (pts i).1 := by simp [evalPoly, vx]

private theorem eval_vy {k : ℕ} (i : Fin k) (pts : Fin k → Point) :
    evalPoly (vy i) pts = (pts i).2 := by simp [evalPoly, vy]

private theorem eval_crossT {k : ℕ} (u v : PolyTriple k) (pts : Fin k → Point) :
    (evalPoly (crossT u v).x pts, evalPoly (crossT u v).y pts, evalPoly (crossT u v).w pts) =
      homCross (evalPoly u.x pts, evalPoly u.y pts, evalPoly u.w pts)
               (evalPoly v.x pts, evalPoly v.y pts, evalPoly v.w pts) := by
  simp only [evalPoly, crossT, homCross, map_sub, map_mul]

private theorem eval_lineT {k : ℕ} (pts : Fin k → Point) (i j : Fin k) :
    (evalPoly (lineT i j).x pts, evalPoly (lineT i j).y pts, evalPoly (lineT i j).w pts) =
      homLine (pts i) (pts j) := by
  rw [lineT, eval_crossT]
  simp only [ptTriple]
  rw [eval_vx, eval_vy, eval_vx, eval_vy]
  simp only [evalPoly, map_one]
  simp [homCross, homLine]

private theorem eval_meetT {k : ℕ} (pts : Fin k → Point) (i j l m : Fin k) :
    (evalPoly (meetT i j l m).x pts, evalPoly (meetT i j l m).y pts, evalPoly (meetT i j l m).w pts) =
      homMeet (pts i) (pts j) (pts l) (pts m) := by
  rw [meetT, eval_crossT, eval_lineT, eval_lineT]; rfl

theorem eval_polyCmpX (pts : Fin 2 → Point) :
    evalPoly polyCmpX pts = (pts 0).1 - (pts 1).1 := by
  simp only [polyCmpX, evalPoly, map_sub, vx, MvPolynomial.eval_X, Bool.false_eq_true, ↓reduceIte]

theorem eval_polyOrient (pts : Fin 3 → Point) :
    evalPoly polyOrient pts = orientReal (pts 0) (pts 1) (pts 2) := by
  simp only [polyOrient, orientReal, evalPoly, map_sub, map_mul, vx, vy, MvPolynomial.eval_X,
    Bool.false_eq_true, ↓reduceIte]

theorem eval_polyMeetXVsPt (pts : Fin 5 → Point)
    (hden : (homMeet (pts 0) (pts 1) (pts 2) (pts 3)).2.2 ≠ 0) :
    let m := homMeet (pts 0) (pts 1) (pts 2) (pts 3)
    evalPoly polyMeetXVsPt pts = (m.1 / m.2.2 - (pts 4).1) * m.2.2 ^ 2 := by
  have hm := eval_meetT pts 0 1 2 3
  have hx : evalPoly (meetT 0 1 2 3).x pts = (homMeet (pts 0) (pts 1) (pts 2) (pts 3)).1 := congrArg Prod.fst hm
  have hw : evalPoly (meetT 0 1 2 3).w pts = (homMeet (pts 0) (pts 1) (pts 2) (pts 3)).2.2 := congrArg (fun z => z.2.2) hm
  change evalPoly (((meetT 0 1 2 3).x - vx 4 * (meetT 0 1 2 3).w) * (meetT 0 1 2 3).w) pts = _
  simp only [evalPoly, map_mul, map_sub]
  change (evalPoly (meetT 0 1 2 3).x pts - evalPoly (vx 4) pts * evalPoly (meetT 0 1 2 3).w pts) *
    evalPoly (meetT 0 1 2 3).w pts = _
  rw [hx, hw, eval_vx]
  generalize homMeet (pts 0) (pts 1) (pts 2) (pts 3) = m at hden ⊢
  field_simp [hden]

theorem eval_polyMeetYVsPt (pts : Fin 5 → Point)
    (hden : (homMeet (pts 0) (pts 1) (pts 2) (pts 3)).2.2 ≠ 0) :
    let m := homMeet (pts 0) (pts 1) (pts 2) (pts 3)
    evalPoly polyMeetYVsPt pts = (m.2.1 / m.2.2 - (pts 4).2) * m.2.2 ^ 2 := by
  have hm := eval_meetT pts 0 1 2 3
  have hy : evalPoly (meetT 0 1 2 3).y pts = (homMeet (pts 0) (pts 1) (pts 2) (pts 3)).2.1 := congrArg (fun z => z.2.1) hm
  have hw : evalPoly (meetT 0 1 2 3).w pts = (homMeet (pts 0) (pts 1) (pts 2) (pts 3)).2.2 := congrArg (fun z => z.2.2) hm
  change evalPoly (((meetT 0 1 2 3).y - vy 4 * (meetT 0 1 2 3).w) * (meetT 0 1 2 3).w) pts = _
  simp only [evalPoly, map_mul, map_sub]
  change (evalPoly (meetT 0 1 2 3).y pts - evalPoly (vy 4) pts * evalPoly (meetT 0 1 2 3).w pts) *
    evalPoly (meetT 0 1 2 3).w pts = _
  rw [hy, hw, eval_vy]
  generalize homMeet (pts 0) (pts 1) (pts 2) (pts 3) = m at hden ⊢
  field_simp [hden]

theorem eval_polyMeetCmpX (pts : Fin 8 → Point)
    (h1 : (homMeet (pts 0) (pts 1) (pts 2) (pts 3)).2.2 ≠ 0)
    (h2 : (homMeet (pts 4) (pts 5) (pts 6) (pts 7)).2.2 ≠ 0) :
    let m1 := homMeet (pts 0) (pts 1) (pts 2) (pts 3)
    let m2 := homMeet (pts 4) (pts 5) (pts 6) (pts 7)
    evalPoly polyMeetCmpX pts = (m1.1 / m1.2.2 - m2.1 / m2.2.2) * (m1.2.2 * m2.2.2) ^ 2 := by
  have hm1 := eval_meetT pts 0 1 2 3
  have hm2 := eval_meetT pts 4 5 6 7
  have hx1 : evalPoly (meetT 0 1 2 3).x pts = (homMeet (pts 0) (pts 1) (pts 2) (pts 3)).1 := congrArg Prod.fst hm1
  have hw1 : evalPoly (meetT 0 1 2 3).w pts = (homMeet (pts 0) (pts 1) (pts 2) (pts 3)).2.2 := congrArg (fun z => z.2.2) hm1
  have hx2 : evalPoly (meetT 4 5 6 7).x pts = (homMeet (pts 4) (pts 5) (pts 6) (pts 7)).1 := congrArg Prod.fst hm2
  have hw2 : evalPoly (meetT 4 5 6 7).w pts = (homMeet (pts 4) (pts 5) (pts 6) (pts 7)).2.2 := congrArg (fun z => z.2.2) hm2
  change evalPoly ((((meetT 0 1 2 3).x * (meetT 4 5 6 7).w - (meetT 4 5 6 7).x * (meetT 0 1 2 3).w) *
    (meetT 0 1 2 3).w) * (meetT 4 5 6 7).w) pts = _
  simp only [evalPoly, map_mul, map_sub]
  change ((evalPoly (meetT 0 1 2 3).x pts * evalPoly (meetT 4 5 6 7).w pts -
    evalPoly (meetT 4 5 6 7).x pts * evalPoly (meetT 0 1 2 3).w pts) *
    evalPoly (meetT 0 1 2 3).w pts) * evalPoly (meetT 4 5 6 7).w pts = _
  rw [hx1, hw1, hx2, hw2]
  generalize homMeet (pts 0) (pts 1) (pts 2) (pts 3) = m1 at h1 ⊢
  generalize homMeet (pts 4) (pts 5) (pts 6) (pts 7) = m2 at h2 ⊢
  field_simp [h1, h2]

theorem eval_polyMeetCmpY (pts : Fin 8 → Point)
    (h1 : (homMeet (pts 0) (pts 1) (pts 2) (pts 3)).2.2 ≠ 0)
    (h2 : (homMeet (pts 4) (pts 5) (pts 6) (pts 7)).2.2 ≠ 0) :
    let m1 := homMeet (pts 0) (pts 1) (pts 2) (pts 3)
    let m2 := homMeet (pts 4) (pts 5) (pts 6) (pts 7)
    evalPoly polyMeetCmpY pts = (m1.2.1 / m1.2.2 - m2.2.1 / m2.2.2) * (m1.2.2 * m2.2.2) ^ 2 := by
  have hm1 := eval_meetT pts 0 1 2 3
  have hm2 := eval_meetT pts 4 5 6 7
  have hy1 : evalPoly (meetT 0 1 2 3).y pts = (homMeet (pts 0) (pts 1) (pts 2) (pts 3)).2.1 := congrArg (fun z => z.2.1) hm1
  have hw1 : evalPoly (meetT 0 1 2 3).w pts = (homMeet (pts 0) (pts 1) (pts 2) (pts 3)).2.2 := congrArg (fun z => z.2.2) hm1
  have hy2 : evalPoly (meetT 4 5 6 7).y pts = (homMeet (pts 4) (pts 5) (pts 6) (pts 7)).2.1 := congrArg (fun z => z.2.1) hm2
  have hw2 : evalPoly (meetT 4 5 6 7).w pts = (homMeet (pts 4) (pts 5) (pts 6) (pts 7)).2.2 := congrArg (fun z => z.2.2) hm2
  change evalPoly ((((meetT 0 1 2 3).y * (meetT 4 5 6 7).w - (meetT 4 5 6 7).y * (meetT 0 1 2 3).w) *
    (meetT 0 1 2 3).w) * (meetT 4 5 6 7).w) pts = _
  simp only [evalPoly, map_mul, map_sub]
  change ((evalPoly (meetT 0 1 2 3).y pts * evalPoly (meetT 4 5 6 7).w pts -
    evalPoly (meetT 4 5 6 7).y pts * evalPoly (meetT 0 1 2 3).w pts) *
    evalPoly (meetT 0 1 2 3).w pts) * evalPoly (meetT 4 5 6 7).w pts = _
  rw [hy1, hw1, hy2, hw2]
  generalize homMeet (pts 0) (pts 1) (pts 2) (pts 3) = m1 at h1 ⊢
  generalize homMeet (pts 4) (pts 5) (pts 6) (pts 7) = m2 at h2 ⊢
  field_simp [h1, h2]

theorem eval_polySideOfMeet (pts : Fin 6 → Point)
    (hden : (homMeet (pts 2) (pts 3) (pts 4) (pts 5)).2.2 ≠ 0) :
    let m := homMeet (pts 2) (pts 3) (pts 4) (pts 5)
    evalPoly polySideOfMeet pts =
      orientReal (pts 0) (pts 1) (m.1 / m.2.2, m.2.1 / m.2.2) * m.2.2 ^ 2 := by
  have hm := eval_meetT pts 2 3 4 5
  have hx : evalPoly (meetT 2 3 4 5).x pts = (homMeet (pts 2) (pts 3) (pts 4) (pts 5)).1 := congrArg Prod.fst hm
  have hy : evalPoly (meetT 2 3 4 5).y pts = (homMeet (pts 2) (pts 3) (pts 4) (pts 5)).2.1 := congrArg (fun z => z.2.1) hm
  have hw : evalPoly (meetT 2 3 4 5).w pts = (homMeet (pts 2) (pts 3) (pts 4) (pts 5)).2.2 := congrArg (fun z => z.2.2) hm
  change evalPoly ((((vx 1 - vx 0) * ((meetT 2 3 4 5).y - vy 0 * (meetT 2 3 4 5).w) -
    (vy 1 - vy 0) * ((meetT 2 3 4 5).x - vx 0 * (meetT 2 3 4 5).w))) * (meetT 2 3 4 5).w) pts = _
  simp only [evalPoly, map_mul, map_sub]
  change (((evalPoly (vx 1) pts - evalPoly (vx 0) pts) *
    (evalPoly (meetT 2 3 4 5).y pts - evalPoly (vy 0) pts * evalPoly (meetT 2 3 4 5).w pts) -
    (evalPoly (vy 1) pts - evalPoly (vy 0) pts) *
    (evalPoly (meetT 2 3 4 5).x pts - evalPoly (vx 0) pts * evalPoly (meetT 2 3 4 5).w pts)) *
    evalPoly (meetT 2 3 4 5).w pts) = _
  rw [hx, hy, hw, eval_vx, eval_vx, eval_vy, eval_vy, orientReal]
  generalize homMeet (pts 2) (pts 3) (pts 4) (pts 5) = m at hden ⊢
  field_simp [hden]

def lineYAt (a b : Point) (x : ℝ) : ℝ :=
  a.2 + (b.2 - a.2) * (x - a.1) / (b.1 - a.1)

theorem eval_polyRayShadow (pts : Fin 5 → Point)
    (h1 : (pts 1).1 - (pts 0).1 ≠ 0) (h2 : (pts 3).1 - (pts 2).1 ≠ 0) :
    evalPoly polyRayShadow pts =
      (lineYAt (pts 0) (pts 1) (pts 4).1 - lineYAt (pts 2) (pts 3) (pts 4).1) *
        (((pts 1).1 - (pts 0).1) * ((pts 3).1 - (pts 2).1)) ^ 2 := by
  simp only [evalPoly, polyRayShadow, lineYAt, vx, vy, map_mul, map_sub, map_add, MvPolynomial.eval_X,
    Bool.false_eq_true, ↓reduceIte]
  field_simp [h1, h2]

/-! ### Packaged `F = 10` predicate routines & zero-ultrafilter agreement theorem -/

abbrev cmpXRoutine : Routine (predRegs polyCmpX) 10 := predRoutine polyCmpX
abbrev orientRoutine : Routine (predRegs polyOrient) 10 := predRoutine polyOrient
abbrev meetXVsPtRoutine : Routine (predRegs polyMeetXVsPt) 10 := predRoutine polyMeetXVsPt
abbrev meetYVsPtRoutine : Routine (predRegs polyMeetYVsPt) 10 := predRoutine polyMeetYVsPt
abbrev meetCmpXRoutine : Routine (predRegs polyMeetCmpX) 10 := predRoutine polyMeetCmpX
abbrev meetCmpYRoutine : Routine (predRegs polyMeetCmpY) 10 := predRoutine polyMeetCmpY
abbrev sideOfMeetRoutine : Routine (predRegs polySideOfMeet) 10 := predRoutine polySideOfMeet
abbrev rayShadowRoutine : Routine (predRegs polyRayShadow) 10 := predRoutine polyRayShadow

theorem suite_agrees (U : Finset Point) :
    ∀ᶠ t in levels,
      (Tie.guards t.1).Suitable U ∧
      (∃ C : Tie.Coding ((Tie.guards t.1).full U), C.send = Tie.image t.2) ∧
      (∀ a ∈ activePool U, ∀ b ∈ activePool U,
        HasSign (decidePred polyCmpX ![a, b]) ((a.eval t).1 - (b.eval t).1)) ∧
      (∀ a ∈ activePool U, ∀ b ∈ activePool U, ∀ c ∈ activePool U,
        HasSign (decidePred polyOrient ![a, b, c]) (orientReal (a.eval t) (b.eval t) (c.eval t))) ∧
      (∀ args : Fin 5 → TaggedPoint, (∀ i, args i ∈ activePool U) →
        HasSign (decidePred polyMeetXVsPt args) (evalPoly polyMeetXVsPt (fun i => (args i).eval t)) ∧
        HasSign (decidePred polyMeetYVsPt args) (evalPoly polyMeetYVsPt (fun i => (args i).eval t)) ∧
        HasSign (decidePred polyRayShadow args) (evalPoly polyRayShadow (fun i => (args i).eval t))) ∧
      (∀ args : Fin 6 → TaggedPoint, (∀ i, args i ∈ activePool U) →
        HasSign (decidePred polySideOfMeet args) (evalPoly polySideOfMeet (fun i => (args i).eval t))) ∧
      (∀ args : Fin 8 → TaggedPoint, (∀ i, args i ∈ activePool U) →
        HasSign (decidePred polyMeetCmpX args) (evalPoly polyMeetCmpX (fun i => (args i).eval t)) ∧
        HasSign (decidePred polyMeetCmpY args) (evalPoly polyMeetCmpY (fun i => (args i).eval t))) := by
  have h2 : ∀ᶠ t in levels, ∀ a ∈ activePool U, ∀ b ∈ activePool U,
      HasSign (decidePred polyCmpX ![a, b]) ((a.eval t).1 - (b.eval t).1) := by
    refine (eventually_all_finset _).mpr fun a _ => (eventually_all_finset _).mpr fun b _ => ?_
    filter_upwards [decidePred_sound polyCmpX ![a, b]] with t ht
    simpa [eval_polyCmpX] using ht
  have h3 : ∀ᶠ t in levels, ∀ a ∈ activePool U, ∀ b ∈ activePool U, ∀ c ∈ activePool U,
      HasSign (decidePred polyOrient ![a, b, c]) (orientReal (a.eval t) (b.eval t) (c.eval t)) := by
    refine (eventually_all_finset _).mpr fun a _ => (eventually_all_finset _).mpr fun b _ =>
      (eventually_all_finset _).mpr fun c _ => ?_
    filter_upwards [decidePred_sound polyOrient ![a, b, c]] with t ht
    simpa [eval_polyOrient] using ht
  have hFin : ∀ {k : ℕ} (P : MvPolynomial (Fin k × Bool) ℝ),
      ∀ᶠ t in levels, ∀ args : Fin k → TaggedPoint, (∀ i, args i ∈ activePool U) →
        HasSign (decidePred P args) (evalPoly P (fun i => (args i).eval t)) := by
    intro k P
    let S : Finset (Fin k → TaggedPoint) :=
      (Fintype.piFinset (fun _ : Fin k => activePool U))
    have hS : ∀ᶠ t in levels, ∀ args ∈ S,
        HasSign (decidePred P args) (evalPoly P (fun i => (args i).eval t)) :=
      (eventually_all_finset S).mpr fun args _ => decidePred_sound P args
    filter_upwards [hS] with t ht args hmem
    exact ht args (Fintype.mem_piFinset.mpr hmem)
  filter_upwards [supported U, h2, h3, hFin polyMeetXVsPt, hFin polyMeetYVsPt,
    hFin polyRayShadow, hFin polySideOfMeet, hFin polyMeetCmpX, hFin polyMeetCmpY] with
    t hs hc2 hc3 h5x h5y h5r h6 h8x h8y
  exact ⟨hs.1, hs.2, hc2, hc3, fun args hm => ⟨h5x args hm, h5y args hm, h5r args hm⟩,
    h6, fun args hm => ⟨h8x args hm, h8y args hm⟩⟩

end DCH.Unified.Merger.PerturbCmp
