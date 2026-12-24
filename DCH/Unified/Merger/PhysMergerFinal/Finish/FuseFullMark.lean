module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseAdjacent
import Mathlib.Tactic

/-! A touched run ends before the first point outside the update. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.AdjacentRun
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}


theorem split_full (lane : x.lane d = pre ++ l::(v::vs ++ tail))
    (west : Boundary l v) (off : ∀ w ∈ tail, w.shortcut ≠ some c.addr)
    (m : v.shortcut = some c.addr) (br : Bracket (x.lane d) c a z) :
    l = a ∧ ∃ mid suffix rest,
      vs = mid ++ suffix ∧ suffix ++ tail = z::rest ∧ ∀ w ∈ mid, w.shortcut = some c.addr := by
  obtain ⟨τ,ord,run⟩ := br.run.exists
  rw [lane,List.pairwise_append,List.pairwise_cons,List.cons_append,List.pairwise_cons] at ord
  have marked := (run v (by simp [lane])).mp m
  have left : l = a := by
    have ml := br.left
    rw [lane,List.cons_append] at ml
    rcases List.mem_append.mp ml with early | ml
    · have lt := ord.2.2 _ early _ List.mem_cons_self
      have lt' := ord.2.1.1 v (by simp)
      have cut := (run l (by simp [lane])).mpr ⟨lt,lt'.trans marked.2⟩
      exact (west _ m cut).elim
    rcases List.mem_cons.mp ml with eq|ml
    · exact eq.symm
    rcases List.mem_cons.mp ml with eq|ml
    · subst a;exact (lt_irrefl _ marked.1).elim
    exact (marked.1.not_ge (ord.2.1.2.1 _ ml).le).elim
  have rz : z ∈ vs ++ tail := by
    have mz := br.right
    rw [lane,List.cons_append] at mz
    rcases List.mem_append.mp mz with early|mz
    · exact (marked.2.not_ge (ord.2.2 _ early v (by simp)).le).elim
    rcases List.mem_cons.mp mz with eq|mz
    · subst z;exact (marked.2.not_ge (ord.2.1.1 v (by simp)).le).elim
    rcases List.mem_cons.mp mz with eq|mz
    · subst z;exact (lt_irrefl _ marked.2).elim
    exact mz
  obtain ⟨mid,rest,eq⟩ := List.append_of_mem rz
  have marked_mid (w) (mw : w ∈ mid) : w.shortcut = some c.addr := by
    have mw' : w ∈ vs ++ tail := by simp [eq,mw]
    have after := ord.2.1.2.1 _ mw'
    have before_ := ord.2.1.2.2
    rw [eq,List.pairwise_append] at before_
    have mem : w ∈ x.lane d := by rw [lane];exact List.mem_append_right _ (.tail _ (.tail _ mw'))
    exact (run w mem).mpr ⟨marked.1.trans after,before_.2.2 w mw z List.mem_cons_self⟩
  rcases List.append_eq_append_iff.mp eq with ⟨xs,head,body⟩ | ⟨xs,head,body⟩
  · cases xs with
    | nil => exact ⟨left,mid,[],rest,by simpa using head.symm,by simpa using body,marked_mid⟩
    | cons u us =>
      have mu : u ∈ mid := by simp [head]
      have mu' : u ∈ tail := by simp [body]
      exact (off _ mu' (marked_mid _ mu)).elim
  exact ⟨left,mid,xs,rest,head,body.symm,marked_mid⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.AdjacentRun
