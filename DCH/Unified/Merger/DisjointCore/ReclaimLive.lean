module
public import DCH.Unified.Merger.DisjointCore.LiveStructural
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Unified.JoinDelete DCH.Merger
open TieBookWrapper (Heap Row Split Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical

def reclaimCoreRoutine : Routine R_core 10 :=
  .seq ⟨8,by have := hregs;omega⟩ (((Placement.both Placement.release).bank 19).bank spare)
    reclaimDraftRoutine

private theorem retirement_price {n k m : ℕ} (sz : k + n = m) :
    19*n+11 + 1 + (core.rate+2)*(1+k) ≤ C_core*(1+m) := by
  apply le_trans _ (Nat.mul_le_mul_right _ bound.property.2.1)
  have le := Nat.mul_le_mul_left core.rate (show 1+k ≤ 1+m by omega)
  rw [Nat.add_mul,Nat.add_mul]
  omega

theorem reclaimCore_runs {d r I H u k h} (s : Store R_core 10) (f : Heap)
    (rep : CoreRep d r I H u k h) (heap : s.heap = h ∪ f) (sep : h.Disjoint f)
    (top : s.reg ⟨9,by have := hregs; omega⟩ = .ptr r) :
    ∃ t w, reclaimCoreRoutine.Runs s t w s.size ∧ t.heap = f ∧ w ≤ C_core*(1+h.keys.card) := by
  obtain ⟨x,g,tab,a,_⟩ := rep.layout
  obtain ⟨y,one,part,ptr⟩ := Placement.retire (s:=small s) a.graph a.placed ⟨heap,sep⟩ top
  let v := wide s
  let b := v.extra (R:=16) (K:=19)
  let z := y.extend b
  let p := Placement.both Placement.release
  have run := p.bank_runs b one
  change (p.bank 19).Runs ((v.base (R:=16) (K:=19)).extend v.extra) z _ _ at run
  rw [Store.extend_base] at run
  have call := (p.bank 19).bank_runs (s.extra (R:=35) (K:=spare)) run
  rw [show v.extend (s.extra (R:=35) (K:=spare)) = s from Store.extend_base s] at call
  have cur : z.reg 9 = .ptr r := ptr
  obtain ⟨t,go,out⟩ := dispose_runs z (by rw [cur];exact a.graph.partition) part.eq part.sep
  have free := dispose.bank_runs (s.extra (R:=35) (K:=spare)) go
  have sz : z.size ≤ s.size := one.output_size
  have n := a.placed.size
  have nd := a.graph.unique
  simp only [Data.ids,List.nodup_cons,List.nodup_append] at nd
  rw [List.toFinset_card_of_nodup (List.Nodup.of_map _ nd.2.1.1.1.1)] at n
  exact ⟨_,_,(Routine.seq_runs ⟨8,by have := hregs;omega⟩ call free).mono le_rfl
    (max_le le_rfl sz),out,retirement_price n.symm⟩

end DCH.Unified.Merger.DisjointCore
