module
public import DCH.Unified.Merger.DisjointCoreCreate.SiteAssemble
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

open Archive SymbolicCreate
open TieBookWrapper (Split)
namespace Incident

variable {x : Data} {b : Bool} {f h g k : Heap} {z : SiteData}
  {ss : List SiteData} {s t : Mem} {ws : List (ℕ × ℕ)} {p q v : Loc}
  {vs xs ys : List Loc} {i a : ℕ} {w u : Word}

abbrev Writes := List (ℕ × ℕ)
def stamp (h : Heap) (i a : ℕ) := updField h (some i) 6 (.ptr a)
def applyAll (h : Heap) : Writes → Heap
  | [] => h
  | (i,a)::ws => applyAll (stamp h i a) ws

def list (a : ℕ) (vs : List Loc) : Writes := vs.map fun v => (v.addr,a)
def touch (z : SiteData) := list z.addr (z.lo.vertex :: z.hi.vertex :: z.inner.dropLast)
def batch (ss : List SiteData) := ss.flatMap touch

def Same (h g : Heap) := ∀ i r, h.lookup i = some r →
  ∃ q, g.lookup i = some q ∧ ∀ j : Fin 10, j ≠ 6 → q j = r j

theorem Same.refl (h) : Same h h := fun _ _ lk => ⟨_,lk,fun _ _ => rfl⟩
theorem Same.trans (l : Same h f) (r : Same f g) : Same h g := by
  intro i v e
  obtain ⟨_,lk,p⟩ := l _ _ e
  obtain ⟨_,rd,q⟩ := r _ _ lk
  exact ⟨_,rd,fun j n => (q j n).trans (p j n)⟩

theorem same (h : Heap) (i a : ℕ) : Same h (stamp h i a) := by
  intro k r lk
  by_cases e : k = i
  · subst k
    exact ⟨_,updField_lookup_self _ _ lk,fun _ ne => Function.update_of_ne ne ..⟩
  exact ⟨_,(updField_lookup_ne _ _ (by simpa using Ne.symm e)).trans lk,fun _ _ => rfl⟩

theorem preserve (h : Heap) (ws : Writes) : Same h (applyAll h ws) := by
  induction ws generalizing h with
  | nil => exact Same.refl h
  | cons w ws ih => exact (same _ _ _).trans (ih _)

theorem append (h : Heap) (l r : Writes) :
    applyAll h (l++r) = applyAll (applyAll h l) r := by
  induction l generalizing h with
  | nil => rfl
  | cons w l ih => exact ih _

theorem keys (h : Heap) (ws : Writes) : (applyAll h ws).keys = h.keys := by
  induction ws generalizing h with
  | nil => rfl
  | cons w ws ih => exact (ih _).trans (updField_keys ..)

def Read (h : Heap) (i : ℕ) (j : Fin 10) (w : Word) :=
  ∃ r, h.lookup i = some r ∧ r j = w

theorem Read.move {j} (l : Read h i j w) (e : Same h g) (ne : j ≠ 6) : Read g i j w := by
  obtain ⟨r,lk,p⟩ := l
  obtain ⟨_,rd,q⟩ := e _ _ lk
  exact ⟨_,rd,(q j ne).trans p⟩

inductive Tour (h : Heap) (a : ℕ) : Word → List Loc → Prop
  | done : Tour h a (.ptr a) []
  | step {v : Loc} {vs : List Loc} {w : Word} (read : Read h v.addr 1 w) (ne : v.addr ≠ a) (tail : Tour h a w vs) :
      Tour h a (.ptr v.addr) (v::vs)

theorem Tour.move (t : Tour h a w vs) (e : Same h g) : Tour g a w vs := by
  induction t with
  | done => exact .done
  | step read ne _ ih => exact .step (read.move e (by decide)) ne ih

end Incident
end DCH.Unified.Merger.DisjointCoreCreate
