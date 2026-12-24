module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Landing
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Forward
open TwoPhaseEngine TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

open FingerTree24Mut (Step)

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}


variable {a b : Loc} {east : Bool}

open FingerTree24Mut (Item Tree24Model)
variable {vs : List Loc} {xs : List Item} {o : Heap} {d : Span}

open Contact (Bank)
open GuardWindowBridge Schedule

open Cursor (along)
open Direct
variable {v q v' q' : Loc} {ys : List Loc}


def crossed (ys : List Loc) (τ : Params) (east : Bool) (a b : Loc) :=
  ys.toFinset.filter fun z => Ribbon.Exposed ys z ∧
    along east (a.eval τ) < along east (z.eval τ) ∧ along east (z.eval τ) ≤ along east (b.eval τ)

def Unique (ys : List Loc) := ∀ {a b : Loc}, a ∈ ys → b ∈ ys → a.addr = b.addr → a = b

theorem walked (surf : Ribbon.Surface x sd h τ T H)
    (inj : Unique (x.lane sd)) (mem : v ∈ x.lane sd) (addr : v.addr = v'.addr)
    (fin : q ∈ x.lane sd) (end_ : q.addr = q'.addr) (walk : Cursor.Walk h east n v' q') :
    along east (v.eval τ) ≤ along east (q.eval τ) ∧ (0 < n → Ribbon.Exposed (x.lane sd) q) ∧
      (crossed (x.lane sd) τ east v q).card ≤ 3*n := by
  induction walk generalizing v with
  | nil =>
    have eq := inj mem fin (addr.trans end_.symm)
    subst v
    refine ⟨le_rfl,by simp,?_⟩
    rw [Nat.le_zero,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
    intro y my
    obtain ⟨_,_,lt,le⟩ := Finset.mem_filter.mp my
    exact lt.not_ge le
  | @cons x' u' y n first tail ih =>
    obtain ⟨u,mu,ad,cl,le,a,b,lt⟩ := landed surf mem addr first
    obtain ⟨le',cl',bnd⟩ := ih mu ad end_
    refine ⟨le.trans le',fun _ => ?_,?_⟩
    · by_cases pos : 0 < n
      · exact cl' pos
      have eq : u = q := by
        have z : n = 0 := by omega
        subst n
        cases tail
        exact inj mu fin (ad.trans end_.symm)
      exact eq ▸ cl
    rw [Nat.mul_succ]
    have h := Finset.card_insert_le u (crossed (x.lane sd) τ east u q)
    have i := Finset.card_insert_le b (insert u (crossed (x.lane sd) τ east u q))
    have j := Finset.card_insert_le a (insert b (insert u (crossed (x.lane sd) τ east u q)))
    apply le_trans _ (show (insert a (insert b (insert u (crossed (x.lane sd) τ east u q)))).card ≤ 3*n + 3 by omega)
    apply Finset.card_le_card
    intro z mz
    obtain ⟨m,clear,lo,hi⟩ := Finset.mem_filter.mp mz
    have memz := List.mem_toFinset.mp m
    rcases lt _ memz clear lo with rfl|rfl|gt
    · simp
    · simp
    apply Finset.mem_insert_of_mem
    apply Finset.mem_insert_of_mem
    rcases gt.eq_or_lt with eq | goal
    · apply Finset.mem_insert.mpr
      left
      apply Contact.lane_inj surf.lane memz mu
      cases east <;> simpa [along] using eq.symm
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨m,clear,goal,hi⟩)

end DCH.Unified.Merger.PhysMergerFinal.Start.Forward
