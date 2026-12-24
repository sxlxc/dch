module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecStatic
import Mathlib.Tactic

/-! The pivot's own field seven dispatches the edit. No test or lookup of a
remote cut is needed to decide whether the pivot is deeply hidden. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open TieBookWrapper (volume values Returned)
open DCH.JoinDelete.Physical (Directory)
variable {P : Invariant} {D E : Directory} {k : ℕ}
open DisjointCoreFront (PerturbedEdit Supplied supplied_replace)
open SpineBack (Output flipUnits)
variable {R A : ℕ}

def EditRuns (P : Invariant) (depth : Bool) (width : R_core ≤ R) (A : ℕ)
    (code : Bool → Bool → Routine R 10) : Prop :=
  ∀ {D root I K u k h J G side p xs flip f g x} {s : Store R 10},
    FundedAt P D root I K u k h x → HistoricalLayout x root I K u h →
    (TaggedCuts x) → Compressed x h g → (depth = true ↔ Deep x (u p)) →
    PerturbedEdit I K side p xs J G flip →
    Split s.heap g f →
    s.reg ⟨0, by have := hregs; omega⟩ = .ptr (u p) →
    s.reg ⟨9, by have := hregs; omega⟩ = .ptr root →
    DirStored10 D f (I.points ∪ xs.toFinset) →
    Supplied D f (s.reg ⟨1, by have := hregs; omega⟩) flip xs →
    ∃ t u' k' h' w, (code flip side).Runs s t w (A * (volume I + xs.length) + f.keys.card) ∧
      t.reg ⟨9, by have := hregs; omega⟩ = .ptr root ∧
      Stored P D root J G u' k' h' ∧
      Output flip D I J G p u' t.heap h' f (t.reg ⟨0, by have := hregs; omega⟩) ∧
      (∀ q ∈ I.visible, q ≠ p → u' q = u q) ∧
      w + k' ≤ k + A * (1 + xs.length + (I.report J).length)

def dispatch (width : R_core ≤ R) (c : Bool → Routine R 10) : Routine R 10 :=
  let j : Fin R := ⟨6,by have := hregs;omega⟩
  let v : Fin R := ⟨7,by have := hregs;omega⟩
  .seq j (rRead ⟨0,by have := hregs;omega⟩ 7 j)
    (.seq j (rConst 1 v) (ifEq j v (c true) (c false)))

theorem Stored.pivot {p : Point} (lay : HistoricalLayout x root I K u h)
    (ends : TaggedCuts x) (mask : Compressed x h g) (vis : p ∈ I.visible) :
    ∃ row, g.lookup (u p) = some row ∧ (row 7 = .scalar 1 ↔ Deep x (u p)) := by
  obtain ⟨v,m,_,addr⟩ := lay.logical.names _ vis
  obtain ⟨pre,tail,eq⟩ := List.append_of_mem m
  obtain ⟨_,rd,_,field⟩ := (of_layout lay ends).cell _ _ _ _ eq
  rw [←addr]
  refine ⟨_,mask.read rd,?_,fun n => compress_mark n⟩
  intro test
  by_contra off
  rw [compress_keep off,field] at test
  exact opt_one test

theorem dispatch_runs {width : R_core ≤ R} {code : Bool → Bool → Bool → Routine R 10}
    (edits : ∀ depth, EditRuns P depth width A (code depth))
    {J : Inputs} {G : Finset Point} {side flip : Bool} {p : Point} {xs : List Point} {s : Store R 10}
    (rep : Stored P D root I K u k g) (edit : PerturbedEdit I K side p xs J G flip)
    (split : Split s.heap g f) (ptr : s.reg ⟨0, by have := hregs; omega⟩ = .ptr (u p))
    (top : s.reg ⟨9, by have := hregs; omega⟩ = .ptr root)
    (dir : DirStored10 D f (I.points ∪ xs.toFinset))
    (pkt : Supplied D f (s.reg ⟨1, by have := hregs; omega⟩) flip xs) :
    ∃ t u' k' h' w, (dispatch width (fun depth => code depth flip side)).Runs s t w
        (A * (volume I + xs.length) + f.keys.card) ∧
      t.reg ⟨9, by have := hregs; omega⟩ = .ptr root ∧
      Stored P D root J G u' k' h' ∧
      Output flip D I J G p u' t.heap h' f (t.reg ⟨0, by have := hregs; omega⟩) ∧
      (∀ q ∈ I.visible, q ≠ p → u' q = u q) ∧
      w + k' ≤ k + (A+5) * (1 + xs.length + (I.report J).length) := by
  obtain ⟨x,h,ready,lay,ends,mask⟩ := rep.layout
  obtain ⟨row,rd,iff_⟩ := Stored.pivot lay ends mask edit.pivot.1
  let j : Fin R := ⟨6,by have := hregs;omega⟩
  let v : Fin R := ⟨7,by have := hregs;omega⟩
  let y := s.put j (row 7)
  let q := y.put v (.scalar 1)
  let b := decide (row 7 = .scalar 1)
  have deep : b = true ↔ Deep x (u p) := (decide_eq_true_iff).trans iff_
  obtain ⟨t,u',k',g',w,run,header,next,ret,stable,paid⟩ :=
    edits b (s:=q) ready lay ends mask deep edit split ptr top dir pkt
  have first := rRead_runs s _ 7 j ptr (split.read rd)
  have next_ := rConst_runs y 1 v
  have decide_ : (Comparison.equal j v).target q = some b := rfl
  have chosen := Routine.branch_runs (P:=code true flip side) (Q:=code false flip side)
    decide_ (t:=t) (k:=w) (peak:=A * (volume I + xs.length) + f.keys.card)
    (by cases e : b <;> rw [e] at run <;> exact run)
  have both := Routine.seq_runs j first (Routine.seq_runs j next_ chosen)
  have room : s.size ≤ A * (volume I + xs.length) + f.keys.card := run.input_size
  have other : y.size ≤ A * (volume I + xs.length) + f.keys.card := room
  exact ⟨t,u',k',g',_,both.mono le_rfl (max_le room (max_le other (max_le room le_rfl))),
    header,next,ret,stable,by rw [Nat.add_mul];omega⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
