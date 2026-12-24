module

public import DCH.Merger.EdgeCursor
import Mathlib.Tactic

/-! Array implementations of ray shooting and the two-stream inversion
scans. Each successful scan returns descriptors into the original arrays.
Their point results, remaining intervals, and inspection counts agree with
the verified forward and backward list specifications. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Overlay

variable {L M : List Point}

structure ArrayShot (L : List Point) where
  point : Option Point
  rest : EdgeCursor L
  tests : ℕ

def ArrayShot.asList (s : ArrayShot L) : Shot := ⟨s.point,s.rest.items,s.tests⟩

def shootArray (r : Probe) (s : EdgeCursor L) : ArrayShot L :=
  if h : 0 < s.size then
    match hit r (.edge (s.head h)) with
    | some z => ⟨some z,s,1⟩
    | none => let rest := shootArray r (s.advance h); {rest with tests := rest.tests+1}
  else ⟨none,s,0⟩
termination_by s.size
decreasing_by have := s.step_size h; omega

theorem shootArray_exact (r : Probe) (s : EdgeCursor L) : (shootArray r s).asList = shoot r s.items := by
  rw [shootArray]
  split
  next h =>
    conv_rhs => rw [s.uncons h,shoot]
    split
    next z hit => simp [hit,ArrayShot.asList,s.uncons h]
    next hit =>
      rw [hit]
      have ih := shootArray_exact r (s.advance h)
      rw [←ih]; rfl
  next h =>
    have nil : s.items = [] := List.length_eq_zero_iff.mp (s.length_items.trans (by omega))
    simp [ArrayShot.asList,nil,shoot]
termination_by s.size
decreasing_by have := s.step_size (by assumption); omega

structure ArrayScan (L M : List Point) where
  hit : Option Point
  left : EdgeCursor L
  right : EdgeCursor M
  visits : ℕ

def ArrayScan.asList (s : ArrayScan L M) : ScanResult := ⟨s.hit,s.left.items,s.right.items,s.visits⟩

def pairHit (back : Bool) (a b : Edge) (lo hi : ℝ) : Option Point :=
  if back then (firstOnPair a.flip b.flip (-hi) (-lo)).map flipX else firstOnPair a b lo hi

def stopAt (back : Bool) (a b : Edge) (lo hi : ℝ) :=
  if back then decide (max a.l.1 b.l.1 ≤ lo) else decide (hi ≤ min a.r.1 b.r.1)

def moveFirst (back : Bool) (a b : Edge) :=
  if back then decide (b.l.1 ≤ a.l.1) else decide (a.r.1 ≤ b.r.1)

def scanArrays (back : Bool) (lo hi : ℝ) (a : EdgeCursor L) (b : EdgeCursor M) : ArrayScan L M :=
  if ha : 0<a.size then
    if hb : 0<b.size then
      let l := a.head ha
      let r := b.head hb
      match pairHit back l r lo hi with
      | some p => ⟨some p,a,b,1⟩
      | none => if stopAt back l r lo hi then ⟨none,a,b,1⟩ else
          let next := if moveFirst back l r then scanArrays back lo hi (a.advance ha) b
            else scanArrays back lo hi a (b.advance hb)
          {next with visits := next.visits+1}
    else ⟨none,a,b,0⟩
  else ⟨none,a,b,0⟩
termination_by a.size+b.size
decreasing_by all_goals first | have := a.step_size ha; omega | have := b.step_size hb; omega

private def spec (back : Bool) (lo hi : ℝ) (A B : List Edge) : ScanResult :=
  if back then scanBackward lo hi A B else scanInversion lo hi A B

private theorem nextPair (back : Bool) (lo hi : ℝ) (a b : Edge) (A B : List Edge) :
    spec back lo hi (a::A) (b::B) =
      match pairHit back a b lo hi with
      | some p => ⟨some p,a::A,b::B,1⟩
      | none => if stopAt back a b lo hi then ⟨none,a::A,b::B,1⟩ else
          let next := if moveFirst back a b then spec back lo hi A (b::B) else spec back lo hi (a::A) B
          {next with visits := next.visits+1} := by
  cases back with
  | false =>
    simp only [spec,pairHit,stopAt,moveFirst,Bool.false_eq_true,↓reduceIte,decide_eq_true_eq]
    rw [scanInversion]
    cases firstOnPair a b lo hi <;> rfl
  | true =>
    simp only [spec,pairHit,stopAt,moveFirst,↓reduceIte,decide_eq_true_eq]
    rw [scanBackward]
    cases firstOnPair a.flip b.flip (-hi) (-lo) <;> rfl

private theorem evalArrays (back : Bool) (lo hi : ℝ) (a : EdgeCursor L) (b : EdgeCursor M) :
    (scanArrays back lo hi a b).asList = spec back lo hi a.items b.items := by
  rw [scanArrays]
  split
  next ha =>
    split
    next hb =>
      conv_rhs => rw [a.uncons ha,b.uncons hb,nextPair]
      cases hit : pairHit back (a.head ha) (b.head hb) lo hi with
      | some p => simp [hit,ArrayScan.asList,a.uncons ha,b.uncons hb]
      | none =>
        simp only [hit]
        cases stop : stopAt back (a.head ha) (b.head hb) lo hi
        · simp only [Bool.false_eq_true,↓reduceIte]
          cases move : moveFirst back (a.head ha) (b.head hb)
          · simp only [Bool.false_eq_true,↓reduceIte]
            rw [←a.uncons ha,←evalArrays back lo hi a (b.advance hb)]; rfl
          · simp only [↓reduceIte]
            rw [←b.uncons hb,←evalArrays back lo hi (a.advance ha) b]; rfl
        · simp [ArrayScan.asList,a.uncons ha,b.uncons hb]
    next hb =>
      have nil : b.items = [] := List.length_eq_zero_iff.mp (b.length_items.trans (by omega))
      cases back <;> simp [ArrayScan.asList,spec,nil,a.uncons ha,scanBackward,scanInversion]
  next ha =>
    have nil : a.items = [] := List.length_eq_zero_iff.mp (a.length_items.trans (by omega))
    cases back <;> simp [ArrayScan.asList,spec,nil,scanBackward,scanInversion]
termination_by a.size+b.size
decreasing_by all_goals first | have := a.step_size (by assumption); omega | have := b.step_size (by assumption); omega

theorem scanArrays_forward (lo hi : ℝ) (a : EdgeCursor L) (b : EdgeCursor M) :
    (scanArrays false lo hi a b).asList = scanInversion lo hi a.items b.items := evalArrays false ..

theorem scanArrays_backward (lo hi : ℝ) (a : EdgeCursor L) (b : EdgeCursor M) :
    (scanArrays true lo hi a b).asList = scanBackward lo hi a.items b.items := evalArrays true ..

end DCH.Merger.Overlay
