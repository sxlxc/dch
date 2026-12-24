module

public import DCH.Merger.InversionPolarity
import Mathlib.Tactic

/-! The reflected inversion scan starts at a right finger. It reads the
two edge streams backwards, reflecting only the current pair at each
comparison. Its surviving suffixes remain backwards cursors. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Overlay
open Set

def flipX (p : Point) : Point := (-p.1,p.2)

def Edge.flip (e : Edge) : Edge := ⟨flipX e.r,flipX e.l⟩

@[simp] theorem flipX_twice (p : Point) : flipX (flipX p) = p := by ext <;> simp [flipX]

theorem Edge.flip_valid {e : Edge} (h : e.Valid) : e.flip.Valid := by
  rcases h with lt|eq
  · exact .inl (neg_lt_neg lt)
  · exact .inr (congrArg flipX eq.symm)

theorem Edge.before_flip {e f : Edge} (h : e.Before f) : f.flip.Before e.flip := by
  rcases h with lt|eq
  · exact .inl (neg_lt_neg lt)
  · exact .inr (congrArg flipX eq.symm)

theorem Edge.on_flip {e : Edge} (valid : e.Valid) (p : Point) : e.flip.On (flipX p) ↔ e.On p := by
  have height : edgeHeight (flipX e.r) (flipX e.l) (-p.1) = edgeHeight e.l e.r p.1 := by
    rcases valid with lt|eq
    · unfold edgeHeight edgeSlope flipX
      dsimp only
      rw [show -e.l.1 - -e.r.1 = e.r.1-e.l.1 by ring]
      field_simp [(sub_pos.mpr lt).ne']
      ring
    · simp [eq,edgeHeight,edgeSlope,flipX]
  change ((-p.1 ∈ Icc (-e.r.1) (-e.l.1)) ∧ p.2 = edgeHeight (flipX e.r) (flipX e.l) (-p.1)) ↔ _
  simp [Edge.On,height,mem_Icc,and_comm]

def ScanResult.flipped (s : ScanResult) : ScanResult :=
  ⟨s.hit.map flipX,s.left.map Edge.flip,s.right.map Edge.flip,s.visits⟩

/-- Lists are already in right-to-left order, as provided by backward
links. Neither input stream is preprocessed by the scan. -/
def scanBackward (lo hi : ℝ) : List Edge → List Edge → ScanResult
  | [], B => ⟨none,[],B,0⟩
  | a::A, [] => ⟨none,a::A,[],0⟩
  | a::A, b::B =>
    match firstOnPair a.flip b.flip (-hi) (-lo) with
    | some p => ⟨some (flipX p),a::A,b::B,1⟩
    | none =>
      if max a.l.1 b.l.1 ≤ lo then ⟨none,a::A,b::B,1⟩
      else
        let next := if b.l.1 ≤ a.l.1 then scanBackward lo hi A (b::B)
          else scanBackward lo hi (a::A) B
        {next with visits := next.visits+1}
termination_by A B => A.length+B.length
decreasing_by all_goals simp

theorem scanBackward_flip (lo hi : ℝ) (A B : List Edge) :
    (scanBackward lo hi A B).flipped = scanInversion (-hi) (-lo) (A.map Edge.flip) (B.map Edge.flip) := by
  induction A,B using scanBackward.induct lo hi with
  | case1 => simp [scanBackward,ScanResult.flipped,scanInversion]
  | case2 => simp [scanBackward,ScanResult.flipped,scanInversion]
  | case3 a A b B p hit =>
    simp [scanBackward,scanInversion,hit,ScanResult.flipped]
  | case4 a A b B hit stop =>
    simp only [scanBackward,List.map_cons,scanInversion,hit]
    have endpoint : -lo ≤ min a.flip.r.1 b.flip.r.1 := by simpa [Edge.flip,flipX] using stop
    simp [ScanResult.flipped,stop,endpoint]
  | case5 a A b B hit stop il ir =>
    simp only [scanBackward,List.map_cons,scanInversion,hit]
    have endpoint : ¬ -lo ≤ min a.flip.r.1 b.flip.r.1 := by simpa [Edge.flip,flipX] using stop
    simp only [stop,endpoint,↓reduceIte]
    by_cases move : b.l.1 ≤ a.l.1
    · have mirrored : a.flip.r.1 ≤ b.flip.r.1 := neg_le_neg move
      simp only [move,mirrored,↓reduceIte]
      have eq := il
      simp only [List.map_cons] at eq
      rw [←eq]; rfl
    · have mirrored : ¬ a.flip.r.1 ≤ b.flip.r.1 := fun h => move (neg_le_neg_iff.mp h)
      simp only [move,mirrored,↓reduceIte]
      have eq := ir
      simp only [List.map_cons] at eq
      rw [←eq]; rfl

theorem scanBackward_cost (lo hi : ℝ) (A B : List Edge) :
    let s := scanBackward lo hi A B
    s.visits + s.left.length + s.right.length ≤ A.length+B.length+1 := by
  have paid := (scanInversion_cost (-hi) (-lo) (A.map Edge.flip) (B.map Edge.flip)).2.2
  rw [←scanBackward_flip] at paid
  simpa [ScanResult.flipped] using paid

def Latest (P : Point → Prop) : Option Point → Prop
  | none => ∀ q, ¬ P q
  | some p => P p ∧ ∀ q, P q → q.1 ≤ p.1

private theorem graph_flip {A : List Edge} (valid : ∀ e ∈ A, e.Valid) (p : Point) :
    Graph (A.map Edge.flip) (flipX p) ↔ Graph A p := by
  constructor
  · rintro ⟨e,hm,on⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    exact ⟨a,ha,(Edge.on_flip (valid a ha) p).mp on⟩
  · rintro ⟨a,ha,on⟩
    exact ⟨a.flip,List.mem_map.mpr ⟨a,ha,rfl⟩,(Edge.on_flip (valid a ha) p).mpr on⟩

theorem scanBackward_correct (lo hi : ℝ) (A B : List Edge)
    (oa : A.Pairwise (fun a b => b.Before a)) (ob : B.Pairwise (fun a b => b.Before a))
    (va : ∀ a ∈ A, a.Valid) (vb : ∀ b ∈ B, b.Valid) :
    Latest (Meeting A B lo hi) (scanBackward lo hi A B).hit := by
  have order (L : List Edge) (h : L.Pairwise (fun a b => b.Before a)) :
      (L.map Edge.flip).Pairwise Edge.Before := List.pairwise_map.mpr (h.imp (fun h => Edge.before_flip h))
  have good (L : List Edge) (h : ∀ a ∈ L, a.Valid) (e) (he : e ∈ L.map Edge.flip) : e.Valid := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    exact Edge.flip_valid (h a ha)
  have result := scanInversion_correct (-hi) (-lo) _ _ (order _ oa) (order _ ob) (good _ va) (good _ vb)
  rw [←scanBackward_flip] at result
  have eq (q : Point) : Meeting (A.map Edge.flip) (B.map Edge.flip) (-hi) (-lo) (flipX q) ↔ Meeting A B lo hi q := by
    simp only [Meeting,graph_flip va,graph_flip vb]
    simp [flipX,mem_Icc,and_comm]
  cases h : (scanBackward lo hi A B).hit with
  | none =>
    simp only [ScanResult.flipped,h,Option.map_none,Earliest] at result
    exact fun q meet => result (flipX q) ((eq q).mpr meet)
  | some p =>
    simp only [ScanResult.flipped,h,Option.map_some,Earliest] at result
    exact ⟨(eq p).mp result.1,fun q meet => neg_le_neg_iff.mp (result.2 (flipX q) ((eq q).mpr meet))⟩

end DCH.Merger.Overlay
