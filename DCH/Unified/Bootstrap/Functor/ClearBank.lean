module

public import DCH.Unified.Bootstrap.Functor.Resident
import Mathlib.Tactic

/-! Clear uses the saved inputs in place. Each sweep may clobber its own
inputs, but the later sweeps use disjoint slots in the cabinet bank. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Primal.Physical PrimaryCatalog PrimaryTicket
open PolyNav PolyNavAlloc Cabinet FunctorQuery

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} (J : PhysJoinDelete M) (S : PhysSecondary hp X)

abbrev WorkRegs (J : PhysJoinDelete M) (S : PhysSecondary hp X) :=
  AddRegs J + RunRegs S + TicketRegs

abbrev Regs (J : PhysJoinDelete M) (S : PhysSecondary hp X) := Cabinet.R 2 + WorkRegs J S
abbrev Mem (J : PhysJoinDelete M) (S : PhysSecondary hp X) := Store (Regs J S) 12
abbrev Code (J : PhysJoinDelete M) (S : PhysSecondary hp X) := Routine (Regs J S) 12
abbrev low := Fin.castAddEmb (n := Cabinet.R 2) (WorkRegs J S)
abbrev guard := low J S (rTmp 2)
abbrev saved (i : Fin 16) := low J S (rBank 2 i)
abbrev header := low J S (rHdr 2)

def route {n : ℕ} (le : n ≤ WorkRegs J S) (f : Fin n → Option (Fin 16))
    (inj : ∀ i k v, f i = some v → f k = some v → i = k) :
    Fin n ↪ Fin (Regs J S) where
  toFun i := match f i with
    | some v => saved J S v
    | none => Fin.natAdd (Cabinet.R 2) (Fin.castLE le i)
  inj' := by
    intro i k eq
    cases hi : f i <;> cases hk : f k <;> simp only [hi, hk] at eq
    · exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))
    · have h := congrArg Fin.val eq
      simp [saved, low, rBank, Cabinet.R] at h
      omega
    · have h := congrArg Fin.val eq
      simp [saved, low, rBank, Cabinet.R] at h
      omega
    · exact inj i k _ hi (hk.trans (congrArg some (Fin.ext (Nat.add_left_cancel
        (show 6 + _ = 6 + _ from congrArg Fin.val eq.symm)))))

def primMap : Fin (ClearRegs J) ↪ Fin (Regs J S) :=
  route J S (by unfold WorkRegs AddRegs RankRegs PairRegs ClearRegs; omega)
    (fun i => if i = auxReg J 1 then some 4 else none)
    (by intro i k v hi hk; split at hi <;> split at hk <;> simp_all)

def navMap : Fin (NavRegs S) ↪ Fin (Regs J S) :=
  route J S (by unfold WorkRegs RunRegs; omega)
    (fun i => if i = nR S 0 then some 7 else if i = nR S 11 then some 8
      else if i = nR S 19 then some 10 else none)
    (by intro i k v hi hk; split_ifs at hi hk <;> simp only [Option.some.injEq] at hi hk <;> omega)

def ticketMap : Fin TicketRegs ↪ Fin (Regs J S) :=
  route J S (by unfold WorkRegs; omega)
    (fun i => if i = 0 then some 0 else if i = 16 then some 1
      else if i = 17 then some 2 else if i = 23 then some 3 else none)
    (by intro i k v hi hk; split_ifs at hi hk <;> simp only [Option.some.injEq] at hi hk <;> omega)

theorem primMap_arg : primMap J S (auxReg J 1) = saved J S 4 := by
  simp [primMap, route]

theorem navMap_arg :
    navMap J S (nR S 0) = saved J S 7 ∧ navMap J S (nR S 11) = saved J S 8 ∧
      navMap J S (nR S 19) = saved J S 10 := by
  simp [navMap, route, nR, Fin.ext_iff]

theorem primMap_out (i : Fin 16) (ne : i ≠ 4) : saved J S i ∉ Set.range (primMap J S) := by
  rintro ⟨k, eq⟩
  have h := congrArg Fin.val eq
  simp only [primMap, route, Function.Embedding.coeFn_mk] at h
  split_ifs at h <;> simp [saved, low, rBank, Cabinet.R] at h <;> omega

theorem navMap_out (i : Fin 16) (le : i.val < 4) : saved J S i ∉ Set.range (navMap J S) := by
  rintro ⟨k, eq⟩
  have h := congrArg Fin.val eq
  simp only [navMap, route, Function.Embedding.coeFn_mk] at h
  split_ifs at h <;> simp [saved, low, rBank, Cabinet.R] at h <;> omega

theorem header_out :
    header J S ∉ Set.range (primMap J S) ∧ header J S ∉ Set.range (navMap J S) ∧
      header J S ∉ Set.range (ticketMap J S) := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨k, eq⟩ <;> have h := congrArg Fin.val eq
  · simp only [primMap, route, Function.Embedding.coeFn_mk] at h
    split_ifs at h <;> simp [header, low, rHdr, saved, rBank, Cabinet.R] at h; omega
  · simp only [navMap, route, Function.Embedding.coeFn_mk] at h
    split_ifs at h <;> simp [header, low, rHdr, saved, rBank, Cabinet.R] at h; omega
  · simp only [ticketMap, route, Function.Embedding.coeFn_mk] at h
    split_ifs at h <;> simp [header, low, rHdr, saved, rBank, Cabinet.R] at h; omega

end DCH.Unified.Bootstrap.Functor
