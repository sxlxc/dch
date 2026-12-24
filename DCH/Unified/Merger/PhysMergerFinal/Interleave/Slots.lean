module
public import DCH.Unified.Merger.PhysMergerFinal.Interleave.Pop
import Mathlib.Tactic

/-! A suffix of the 24 saved slots. The lowest live index is determined
by how many slots remain. A retired row still occupies its original slot. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Interleave
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open DCH.Unified.JoinDelete
open Fusion
open Decode (Signal Tape Stacked Grouped Traced)
open Reverse (Entry Sheet Links)
open Refinement (Arena active Extra Whole Mode Roles Contacts Identified description mode)
open Launch (Report oldInner edited family StageWidth BankSize)
open Refresh (Parcel Packet)
open CertRefine.Seed (Contains)
open Probe (Count pos)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory}
  {w : Work root I J K G u b flip p xs h f src out} {τ : Params}
  {x : Data} {sd : Bool} {base g : Heap} {r : Report} {tags : Roles}
  {d t v : Arena} {s : State} {i : Fin 24} {side : Bool}
  {ds : List Signal} {cs : List (List Signal)} {es ys : List Entry} {en : Entry}
  {k limit n : ℕ}
abbrev Band (w : Work root I J K G u b flip p xs h f src out) (τ : Params) :=
  SiteBand (oldInner w τ) (edited w τ) (family w τ)
variable {A B bands : List (Band w τ)} {plans : List (Packet w τ)}
  {W : EdgeWindows (oldInner w τ) (discretize (edited w τ) (family w τ))}
  {rs : List (Refine.Report (oldInner w τ) (edited w τ) (family w τ))}
  {p₀ : Packet w τ}

def slotAt (n : ℕ) (le : n+1 ≤ 24) : Fin 24 := ⟨24-(n+1),by omega⟩

def PlanAt (w : Work root I J K G u b flip p xs h f src out) (τ : Params)
    (r : Report) (tags : Roles) (i : Fin 24) : Option (Packet w τ) → Prop
  | none => mode r tags i = .vacant
  | some p => mode r tags i = description p ∧ Contacts w τ r i p

structure Slots (w : Work root I J K G u b flip p xs h f src out) (τ : Params)
    (r : Report) (tags : Roles) (n : ℕ) (plans : List (Packet w τ)) : Prop where
  len : plans.length ≤ n
  at_ : ∀ i : Fin 24, 24-n ≤ i.val → PlanAt w τ r tags i plans[i.val-(24-n)]?

theorem Slots.init (ok : Refinement.agrees r tags plans)
    (contacts : ∀ i : Fin 24, ∀ h : i.val < plans.length, Contacts w τ r i plans[i.val]) :
    Slots w τ r tags 24 plans := by
  refine ⟨ok.1,?_⟩
  intro i _
  have eq := ok.2 i
  simp only [Nat.sub_self,Nat.sub_zero]
  by_cases lt : i.val < plans.length
  · rw [List.getElem?_eq_getElem lt] at eq ⊢
    exact ⟨eq,contacts _ lt⟩
  rw [List.getElem?_eq_none (by omega : plans.length ≤ i.val)] at eq ⊢
  exact eq

theorem Slots.pop (slots : Slots w τ r tags (n+1) plans) (le : n+1 ≤ 24) :
    PlanAt w τ r tags (slotAt n le) plans.head? ∧ Slots w τ r tags n plans.tail := by
  have first := slots.at_ (slotAt n le) le_rfl
  change PlanAt w τ r tags _ plans[(24-(n+1))-(24-(n+1))]? at first
  rw [Nat.sub_self,←List.head?_eq_getElem?] at first
  refine ⟨first,⟨by rw [List.length_tail];have := slots.len;omega,?_⟩⟩
  intro i hi
  rw [List.getElem?_tail,show i.val-(24-n)+1 = i.val-(24-(n+1)) by omega]
  exact slots.at_ i (by omega)

def issued (code : Fin 24 → Mode → Code) : (n : ℕ) → n ≤ 24 → Code
  | 0, _ => .skip _ _
  | n+1, le => .seq guard (branch (slotAt n le) (code (slotAt n le)))
      (issued code n (Nat.le_of_succ_le le))


end DCH.Unified.Merger.PhysMergerFinal.Start.Interleave
