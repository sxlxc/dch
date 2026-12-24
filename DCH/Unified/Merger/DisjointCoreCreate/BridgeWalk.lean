module
public import DCH.Unified.Merger.DisjointCoreCreate.BridgeBank
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

namespace Bridge
abbrev Program := Routine R_core 10
def slot (i : Fin 16) := Fin.castAdd spare (Fin.castAdd 19 i)

def walk (visit : Program) : Program := repeatWhileNeq (slot 14) (slot 13) (slot 8)
  (.seq (slot 8) visit (inCore (program 10)))

def traverse (visit : Program) : Program := .seq (slot 8) (inCore (program 8)) (walk visit)

/-- A visitor may change the archive and the incidence fields. It returns the
right cursor and enough of the suffix links to continue the scan. -/
structure Visitor (visit : Program) (peak : ℕ)
    (inv : List (Loc × Loc) → Bank → ℕ → Prop) : Prop where
  size : ∀ {es s c}, inv es s c → s.size ≤ peak
  finish : ∀ {s t xs ys c}, inv [] s c → Found (small s) (small t) xs ys → inv [] t c
  run : ∀ {s t xs p q qs c}, inv ((p,q)::mixed (q::qs)) s c →
    Found (small s) (small t) xs (q::qs) → (small t).reg 14 = .ptr p.addr →
    ∃ u w r, visit.Runs t u w peak ∧ inv (mixed (q::qs)) u r ∧ w+r ≤ c ∧
      Path u.heap (q::qs) ∧ (small u).reg 10 = .ptr q.addr

variable {visit : Program} {peak : ℕ} {inv : List (Loc × Loc) → Bank → ℕ → Prop}
  {s t : Bank} {xs ys : List Loc} {c : ℕ}

theorem walk_runs (v : Visitor visit peak inv) (es : List (Loc × Loc)) (eq : mixed xs = es)
    (a : inv es s c) (found : Found (small s) (small t) xs ys) :
    ∃ z r, (walk visit).Runs t z (13*ys.length+12*es.length+1+c) peak ∧ inv [] z r := by
  induction es generalizing s t c xs ys with
  | nil =>
    have edge := found.edge
    generalize e : (small t).reg 14 = w at edge
    have stop : t.reg (slot 14) = t.reg (slot 13) := by
      cases edge with
      | done => exact e.trans found.nil.symm
      | hit h => rw [eq] at h;contradiction
    have out := v.finish a found
    exact ⟨_,_,(whileNeq_done stop).mono (by omega) (v.size out),out⟩
  | cons e es ih =>
    have edge := found.edge
    generalize l : (small t).reg 14 = w at edge
    cases edge with
    | done h => rw [eq] at h;contradiction
    | @hit p q qs h lt =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj (eq.symm.trans h)
      obtain ⟨u,k,r,go,post,pth,valid,cur⟩ := v.run a found l
      obtain ⟨y,zs,next_,res⟩ := bank_runs (s:=u) (port:=10) valid cur
      obtain ⟨z,d,back,end_⟩ := ih rfl post res
      have ne : t.reg (slot 14) ≠ t.reg (slot 13) := by
        change (small t).reg 14 ≠ (small t).reg 13
        simp [l,found.nil]
      have sz : t.size = s.size := found.toFrame.size
      have sy : y.size = u.size := res.toFrame.size
      have lim := res.edge.bound
      refine ⟨z,d,(whileNeq_step ne (Routine.seq_runs (slot 8) go next_) back).mono ?_ ?_,end_⟩
      · simp only [List.length_cons] at lim ⊢
        omega
      exact max_le (max_le (sz.le.trans (v.size a)) (max_le le_rfl (v.size post)))
        (max_le (sy.le.trans (v.size post)) le_rfl)

theorem traverse_runs (v : Visitor visit peak inv) (a : inv (mixed xs) s c)
    (path : Path s.heap xs) (cur : (small s).reg 8 = first xs) :
    ∃ z r, (traverse visit).Runs s z (25*xs.length+11+c) peak ∧ inv [] z r := by
  obtain ⟨t,ys,go,res⟩ := bank_runs path cur
  obtain ⟨z,r,rest,out⟩ := walk_runs v _ rfl a res
  have := mixed_length xs
  have := res.edge.bound
  exact ⟨z,r,(Routine.seq_runs (slot 8) go rest).mono (by omega) (max_le (v.size a) le_rfl),out⟩

end Bridge

end DCH.Unified.Merger.DisjointCoreCreate
