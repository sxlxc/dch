module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPerformed
import Mathlib.Tactic

/-! Initialize only the small input ports of an appended machine and preserve the preceding register bank. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open FingerTree24Mut (Step)
open TwoPhaseEngine Fusion MergerBands
open Refine (StackRows stackHead)
open DCH.Unified.JoinDelete
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
namespace WingChain
variable {s t : Small} {f g h : Heap} {z y : SiteData} {p q r : Word}
  {xs ys zs : List SiteData}

open CutList
variable {i j : Fin 10}

open BackPrep (Source)
namespace Mount
variable {M N D : ℕ} (loc : Fin N ↪ Fin D)
  (zero : Fin M) (args : Fin N → Source M) (c : Routine D 10)

def base (M D : ℕ) : Fin M ↪ Fin (M+D) := Fin.castAddEmb _
def reach (loc : Fin N ↪ Fin D) (M : ℕ) := loc.trans (Banks.right M D)

theorem far (k : Fin M) (j : Fin N) : base M D k ≠ reach loc M j := by
  intro e
  have bad : k.val = M + (loc j).val := congrArg Fin.val e
  omega

def filled : Routine (M+D) 10 :=
  .seq (base M D zero) (Dock.fill (base M D) (reach loc M) (far loc) zero args)
    (RegisterMap.program c (Banks.right M D))

def values (r : Fin M → Word) (blank : Fin D → Word) :=
  RegisterMap.words loc blank (Dock.data args r)

theorem values_get (r : Fin M → Word) (blank : Fin D → Word) (k : Fin N) :
    values loc args r blank (loc k) = Dock.data args r k :=
  RegisterMap.inside ..

variable {r : Fin M → Word} {blank : Fin D → Word}

theorem mapping (r : Fin M → Word) (blank : Fin D → Word) (g : Heap) :
    RegisterMap.store (reach loc M) (Banks.store r blank g).reg ⟨Dock.data args r,g⟩ =
      Banks.store r (values loc args r blank) g := by
  apply (Store.mk.injEq ..).mpr
  refine ⟨?_,rfl⟩
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact (RegisterMap.outside _ _ _ (fun k => Ne.symm (far loc j k))).trans
      ((Banks.left_reg ..).trans (Banks.left_reg ..).symm)

  rw [Fin.addCases_right]
  by_cases h : ∃ k, loc k = j
  · obtain ⟨k,rfl⟩ := h
    exact (RegisterMap.inside (reach loc M) _ _ k).trans
      (values_get loc args r blank k).symm
  have off (k) : loc k ≠ j := fun e => h ⟨_,e⟩
  have out (k) : reach loc M k ≠ Fin.natAdd M j := fun e =>
    off k ((Banks.right M D).injective e)
  exact (RegisterMap.outside _ _ _ out).trans
    ((Banks.right_reg ..).trans (RegisterMap.outside loc blank (Dock.data args r) off).symm)

theorem filled_runs {t : Store D 10} {cost peak : ℕ}
    (nil_ : r zero = .nil)
    (call : c.Runs ⟨values loc args r blank,h⟩ t cost peak) :
    (filled loc zero args c).Runs (Banks.store r blank h) (Banks.store r t.reg t.heap)
      (Dock.cost zero args + 1 + cost) (max h.keys.card peak) := by
  have transfer := Dock.fill_runs (base M D) (reach loc M) (far loc)
    zero args (Banks.store r blank h) ((Banks.left_reg ..).trans nil_)
  have same : (Banks.store r blank h).reg ∘ base M D = r := funext fun _ => Banks.left_reg ..
  rw [same,show (Banks.store r blank h).heap = h from rfl,mapping] at transfer
  exact Routine.seq_runs _ transfer (Banks.right_runs call)

end Mount
end WingChain
end DCH.Unified.Merger.PhysMergerFinal.Finish
