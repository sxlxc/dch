module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ScrubPair
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

variable {first : First a target elapsed τ}

namespace Block

abbrev scratchWidth := Pocket + Wipe
abbrev area (N : ℕ) := 16 + (scratchWidth + N)
abbrev count (N : ℕ) := width (Reserve (area N))
abbrev Frame (N : ℕ) := Store (count N) 10

def below (i : Fin bankSize) : Fin Wide :=
  Fin.castAdd Wipe (Fin.castAdd Pad (Fin.castAdd (8+8) i))
def above (N : ℕ) (i : Fin scratchWidth) : Fin (area N) :=
  Fin.natAdd 16 (Fin.castAdd N i)
def later (N : ℕ) (i : Fin N) : Fin (area N) :=
  Fin.natAdd 16 (Fin.natAdd scratchWidth i)

def embed (N : ℕ) (i : Fin Wide) : Fin (count N) :=
  if h : i.val < bankSize then layout _ ⟨i.val,h⟩ else
    spareMap _ (above N ⟨i.val-bankSize,by
      have := i.isLt
      unfold Wide Room Depth at this
      unfold scratchWidth Pocket;omega⟩)

def kit (N : ℕ) : Fin Wide ↪ Fin (count N) where
  toFun := embed N
  inj' := by
    intro i j e
    simp only [embed] at e
    split_ifs at e
    · have eq := congrArg Fin.val ((layout _).injective e)
      exact Fin.ext eq
    · exact (free _ _ _ e).elim
    · exact (free _ _ _ e.symm).elim
    have eq := congrArg Fin.val ((spareMap _).injective e)
    change 16 + (i.val - bankSize) = 16 + (j.val - bankSize) at eq
    apply Fin.ext;omega

theorem kit_below (N : ℕ) (i : Fin bankSize) : kit N (below i) = layout _ i := by
  have lt : (below i).val < bankSize := i.isLt
  simp only [kit,embed,Function.Embedding.coeFn_mk,dite_eq_left lt]
  rfl

theorem kit_away (N : ℕ) (j : Fin (area N)) (off : ∀ k, above N k ≠ j)
    (i : Fin Wide) : kit N i ≠ spareMap _ j := by
  change embed N i ≠ _
  unfold embed
  split
  · exact free _ _ _
  exact fun h => off _ ((spareMap _).injective h)

theorem later_free (N : ℕ) (i : Fin N) : ∀ k, above N k ≠ later N i := by
  intro k e
  have eq := congrArg Fin.val e
  change 16 + k.val = 16 + (scratchWidth + i.val) at eq
  omega

theorem scan_free (N : ℕ) (i : Fin 16) :
    ∀ k, above N k ≠ Fin.castAdd (scratchWidth+N) i := by
  intro k e
  have eq := congrArg Fin.val e
  change 16 + k.val = i.val at eq
  omega

theorem slate_eq (r : Frame N) :
    ∃ t v u, RegisterMap.gather (kit N) r =
      slate (r.reg ∘ layout _) t v u r.heap := by
  let a := RegisterMap.gather (kit N) r
  have eq : a.base.base.base = (⟨r.reg ∘ layout _,r.heap⟩ : Store bankSize 10) := by
    apply (Store.mk.injEq ..).mpr
    refine ⟨?_,rfl⟩
    funext i
    exact congrArg r.reg (kit_below N i)
  refine ⟨a.base.base.extra,a.base.extra,a.extra,?_⟩
  change a = ((Store.extend (⟨r.reg ∘ layout _,r.heap⟩ : Store bankSize 10)
    a.base.base.extra).extend a.base.extra).extend a.extra
  rw [←eq,Store.extend_base,Store.extend_base,Store.extend_base]

theorem stable {r : Finish.State (Reserve (area N))}
    (start : First a (middle r) elapsed τ) (y : DisjointCoreTwoPhase.State)
    (v : Refine.Scratch) (g : Fin 3 → List ℕ) :
    Saved job y ((Ends.updated r y v g).reg ∘ layout _) := by
  have eq : (Ends.updated r y v g).reg ∘ layout _ = (returnFrom r y v).reg ∘ layout _ := by
    funext i
    exact RegisterMap.outside _ _ _ (fun j =>
      (free _ i (Fin.castAdd (scratchWidth+N) j)).symm)
  rw [eq]
  exact read start y v

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
