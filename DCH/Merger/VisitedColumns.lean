module

public import DCH.Merger.CursorScans
import Mathlib.Tactic

/-! Only endpoints in the actual interval swept before a hit pay for a
scan. This gives a column-local bound even if the unswept remainder of a
window is very long. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Overlay
open Set

def stopColumn (back : Bool) (e : Edge) := if back then e.l.1 else e.r.1

def counted (back : Bool) (lo hi : ℝ) (E : List Edge) :=
  (E.filter fun e => decide (stopColumn back e ∈ Icc lo hi)).length

theorem counted_cons {b : Bool} {lo hi : ℝ} {e : Edge} (h : stopColumn b e ∈ Icc lo hi) (E : List Edge) :
    counted b lo hi (e::E) = counted b lo hi E + 1 := by
  simp only [counted,List.filter_cons,h,decide_true,↓reduceIte,List.length_cons]

theorem pass_head {e : Edge} {E : List Edge} {p : Point} (ord : (e::E).Pairwise Edge.Before)
    (found : Graph E p) : e.r.1 ≤ p.1 := by
  obtain ⟨f,hf,hp⟩ := found
  rcases (List.pairwise_cons.mp ord).1 f hf with lt|eq
  · exact lt.le.trans hp.1.1
  · exact (congrArg Prod.fst eq).le.trans hp.1.1

theorem pass_head_rev {e : Edge} {E : List Edge} {p : Point} (ord : (e::E).Pairwise fun a b => b.Before a)
    (found : Graph E p) : p.1 ≤ e.l.1 := by
  obtain ⟨f,hf,hp⟩ := found
  rcases (List.pairwise_cons.mp ord).1 f hf with lt|eq
  · exact hp.1.2.trans lt.le
  · exact hp.1.2.trans_eq (congrArg Prod.fst eq)

private theorem shoot_on {r : Probe} {E : List Edge} {p : Point} (valid : ∀ e ∈ E, e.Valid)
    (answer : (shoot r E).point = some p) : Graph E p := by
  induction E with
  | nil => simp [shoot] at answer
  | cons e E ih =>
    cases h : hit r (.edge e) with
    | some z =>
      have eq : z=p := by simpa [shoot,h] using answer
      exact ⟨e,by simp,eq ▸ (hit_sound (f := .edge e) (valid _ (by simp)) h).2⟩
    | none =>
      obtain ⟨z,hz,on⟩ := ih (fun f hf => valid _ (List.mem_cons_of_mem _ hf)) (by simpa [shoot,h] using answer)
      exact ⟨z,List.mem_cons_of_mem _ hz,on⟩

theorem shoot_visited {r : Probe} {E : List Edge} {p : Point} (back : Bool) (lo hi : ℝ)
    (valid : ∀ e ∈ E, e.Valid) (ordered : E.Pairwise fun a b => if back then b.Before a else a.Before b)
    (boundary : ∀ e ∈ E, if back then e.l.1 ≤ hi else lo ≤ e.r.1) (range : p.1 ∈ Icc lo hi)
    (answer : (shoot r E).point = some p) : (shoot r E).tests ≤ counted back lo hi E + 1 := by
  induction E with
  | nil => simp [shoot,counted]
  | cons e E ih =>
    have good (f) (hf : f∈E) := valid f (List.mem_cons_of_mem _ hf)
    cases h : hit r (.edge e) with
    | some z => simp [shoot,h]
    | none =>
      have tail : (shoot r E).point = some p := by simpa [shoot,h] using answer
      have on := shoot_on good tail
      have step := ih good (List.pairwise_cons.mp ordered).2 (fun f hf => boundary f (List.mem_cons_of_mem _ hf)) tail
      have side := boundary e (by simp)
      have reaches : stopColumn back e ∈ Icc lo hi := by
        cases back with
        | false =>
          have passed := pass_head (by simpa using ordered) on
          exact ⟨side,passed.trans range.2⟩
        | true =>
          have passed := pass_head_rev (by simpa using ordered) on
          exact ⟨range.1.trans passed,side⟩
      simp only [shoot,h,counted_cons reaches]
      omega

private theorem inversion_on {A B : List Edge} {lo hi : ℝ} {p : Point}
    (oa : A.Pairwise Edge.Before) (ob : B.Pairwise Edge.Before) (va : ∀ a ∈ A, a.Valid) (vb : ∀ b ∈ B, b.Valid)
    (ans : (scanInversion lo hi A B).hit = some p) : Graph A p ∧ Graph B p := by
  have h := scanInversion_correct lo hi A B oa ob va vb
  rw [ans] at h; exact h.1.2

theorem inversion_visited (lo hi : ℝ) (A B : List Edge) (oa : A.Pairwise Edge.Before) (ob : B.Pairwise Edge.Before)
    (va : ∀ a ∈ A, a.Valid) (vb : ∀ b ∈ B, b.Valid) (sa : ∀ a ∈ A, lo ≤ a.r.1) (sb : ∀ b ∈ B, lo ≤ b.r.1)
    {p : Point} (ans : (scanInversion lo hi A B).hit = some p) :
    (scanInversion lo hi A B).visits ≤ counted false lo p.1 A + counted false lo p.1 B + 1 := by
  induction A,B using scanInversion.induct lo hi with
  | case1 => simp [scanInversion] at ans
  | case2 => simp [scanInversion] at ans
  | case3 a A b B p found => simp [scanInversion,found]
  | case4 a A b B no stop => simp [scanInversion,no,stop] at ans
  | case5 a A b B no stop il ir =>
    by_cases mov : a.r.1 ≤ b.r.1
    · simp only [scanInversion,no,stop,mov,↓reduceIte] at ans ⊢
      have good (z) (hz : z ∈ A) := va z (List.mem_cons_of_mem _ hz)
      have ord := (List.pairwise_cons.mp oa).2
      have passed := pass_head oa (inversion_on ord ob good vb ans).1
      have within : stopColumn false a ∈ Icc lo p.1 := ⟨sa _ (by simp),passed⟩
      have charged := il ord ob good vb (fun z hz => sa z (List.mem_cons_of_mem _ hz)) sb ans
      rw [counted_cons within]
      omega
    · simp only [scanInversion,no,stop,mov,↓reduceIte] at ans ⊢
      have good (z) (hz : z ∈ B) := vb z (List.mem_cons_of_mem _ hz)
      have ord := (List.pairwise_cons.mp ob).2
      have passed := pass_head ob (inversion_on oa ord va good ans).2
      have within : stopColumn false b ∈ Icc lo p.1 := ⟨sb _ (by simp),passed⟩
      have charged := ir oa ord va good sa (fun z hz => sb z (List.mem_cons_of_mem _ hz)) ans
      rw [counted_cons within]
      omega

theorem backward_visited (lo hi : ℝ) (A B : List Edge) (oa : A.Pairwise fun a b => b.Before a)
    (ob : B.Pairwise fun a b => b.Before a) (va : ∀ a ∈ A, a.Valid) (vb : ∀ b ∈ B, b.Valid)
    (sa : ∀ a ∈ A, a.l.1 ≤ hi) (sb : ∀ b ∈ B, b.l.1 ≤ hi) {p : Point} (ans : (scanBackward lo hi A B).hit = some p) :
    (scanBackward lo hi A B).visits ≤ counted true p.1 hi A + counted true p.1 hi B + 1 := by
  have eq := scanBackward_flip lo hi A B
  have point : (scanInversion (-hi) (-lo) (A.map Edge.flip) (B.map Edge.flip)).hit = some (flipX p) := by
    rw [←eq]; simp [ScanResult.flipped,ans]
  have ord (E : List Edge) (h : E.Pairwise fun a b => b.Before a) : (E.map Edge.flip).Pairwise Edge.Before :=
    List.pairwise_map.mpr (h.imp (fun h => Edge.before_flip h))
  have valid (E : List Edge) (h : ∀ e ∈ E, e.Valid) (e) (mem : e ∈ E.map Edge.flip) : e.Valid := by
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp mem; exact Edge.flip_valid (h _ hf)
  have side (E : List Edge) (h : ∀ e ∈ E, e.l.1 ≤ hi) (e) (mem : e ∈ E.map Edge.flip) : -hi ≤ e.r.1 := by
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp mem; exact neg_le_neg (h _ hf)
  have result := inversion_visited (-hi) (-lo) _ _ (ord A oa) (ord B ob) (valid A va) (valid B vb) (side A sa) (side B sb) point
  have same (E : List Edge) : counted false (-hi) (flipX p).1 (E.map Edge.flip) = counted true p.1 hi E := by
    simp only [counted,List.filter_map,List.length_map,Function.comp_def,stopColumn,Edge.flip,flipX,↓reduceIte,
      Bool.false_eq_true,mem_Icc,neg_le_neg_iff,and_comm]
  rwa [←eq,same,same] at result

end DCH.Merger.Overlay
